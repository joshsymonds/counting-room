"""Integer state update, priced joint vs separate sparse Walsh readers."""
import struct
import numpy as np
from closure import design
from repair import probes

SIZE=123
VOCAB=32000
HEADER=struct.Struct("<4sHHHHHH")


def step(state,token):
    node=state>>8
    if token not in (2654,7254) or node>=3:
        raise ValueError("outside the finite tree")
    return ((2*node+1+(token==7254))<<8)|(state&255)


def basis(mode):
    if mode==0:
        return np.eye(7)
    # Root and two separate levels. Use the sign contrasts at each level.
    h=np.eye(7)
    a=np.array([[1,1],[1,-1]])/np.sqrt(2)
    h[1:3,1:3]=a
    h[3:,3:]=np.kron(a,a)
    if mode==2:
        # Orthogonal mixing of the three level averages, DC first.
        b=np.array([[1,2**.5,2],[2**.5,-1,0],[2,8**.5,-3.]])
        h[[0,1,3]]=(b/np.linalg.norm(b,axis=1,keepdims=True))@h[[0,1,3]]
    assert np.allclose(h@h.T,np.eye(7))
    return h


def select(x,target):
    # Global budget. Orthogonal matching pursuit on seven independent
    # outputs after rotating the suffix index.
    resid=target.copy()
    chosen=[[] for _ in range(7)]
    norms=np.sum(x*x,axis=0)
    score=np.sum((x.T@resid)**2,axis=2)/norms
    for _ in range(SIZE):
        i,j=np.unravel_index(score.argmax(),score.shape)
        chosen[i].append(int(j))
        u=x[:,chosen[i]]
        coef=np.linalg.lstsq(u,target[i],rcond=1e-8)[0]
        resid[i]=target[i]-u@coef
        score[i]=np.sum((x.T@resid[i])**2,axis=1)/norms
        score[i,chosen[i]]=-1
    blob=bytearray()
    for i,cols in enumerate(chosen):
        coeff=np.linalg.lstsq(x[:,cols],target[i],rcond=1.e-8)[0]
        for j,row in zip(cols,coeff):
            blob.extend(struct.pack("<H",i*93+j))
            blob.extend(row.astype("<f4").tobytes())
    assert len(blob)==66*SIZE
    return blob


def pack(y,tr,x,mode):
    avg=sum(p[tr].mean(0,dtype=float) for p in y)/7
    ids=np.argsort(-avg)[:128].astype('<u2')
    avg[ids]=0
    # One byte per tail word on an absolute logarithmic grid.
    tail=avg/avg.sum()
    code=np.where(tail>0,np.clip(255+np.rint(8*np.log2(np.maximum(tail,1.e-40))),1,255),0).astype('u1')
    p=y[:,tr[:,None],ids].astype(float)
    a=np.sqrt(np.concatenate((p,np.maximum(0,1-p.sum(2,keepdims=True))),axis=2))
    out=np.linalg.eigh(sum(t.T@t for t in a))[1][:,-16:].T.astype('<f4')
    if mode==3:
        keep=[]
        for j in range(x.shape[1]):
            if np.linalg.matrix_rank(x[tr][:,keep+[j]])>len(keep):
                keep.append(j)
        coeff=np.zeros((7,93,16))
        for j,target in enumerate(a@out.T):
            coeff[j,keep]=np.linalg.lstsq(x[tr][:,keep],target,rcond=1e-8)[0]
        def quant(u):
            scales=(np.abs(u).max(1)/127).astype('<f2')
            codes=np.clip(np.rint(u/np.where(scales==0,1,scales)[:,None]),-127,127).astype('i1')
            return scales.tobytes()+codes.tobytes()
        return (HEADER.pack(b'CR01',mode,651,128,16,2654,7254)+ids.tobytes()+code.tobytes()
                +quant(out)+quant(coeff.reshape(651,16)))
    z=np.einsum('ij,jkl->ikl',basis(mode),a@out.T)
    terms=select(x[tr],z)
    return HEADER.pack(b'CR01',mode,SIZE,128,16,2654,7254)+ids.tobytes()+code.tobytes()+out.tobytes()+terms


def read(blob,states,tail_override=None,correction=None):
    x=design(np.unpackbits((states&255).astype('u1')[:,None],axis=1)).astype('f')
    magic,mode,n,k,r,left,right=HEADER.unpack_from(blob)
    assert (magic,n,k,r,left,right)==(b'CR01',651 if mode==3 else SIZE,128,16,2654,7254)
    offset=HEADER.size
    def take(dtype,num):
        nonlocal offset
        v=np.frombuffer(blob,dtype,count=num,offset=offset)
        offset+=v.nbytes
        return v
    ids=take('<u2',k)
    if tail_override is None:
        codes=take('u1',VOCAB)
        tail=np.where(codes==0,0,np.exp2((codes.astype('f')-255)/8))
        tail/=tail.sum()
    else:
        tail=tail_override
    if mode==3:
        def dequant(m,d):
            scales=take('<f2',m).astype('f')
            return scales[:,None]*take('i1',m*d).reshape(m,d)
        out=dequant(16,129)
        coeff=dequant(651,16).reshape(7,93,16)
        z=np.einsum('ij,ijk->ik',x,coeff[states>>8])
    else:
        out=take('<f4',(k+1)*r).reshape(r,k+1)
        h=basis(mode).T.astype('f')
        z=np.zeros((len(states),r),dtype='f')
        for _ in range(n):
            i,j=divmod(int(take('<u2',1)[0]),93)
            w=h[states>>8,i]*x[:,j]
            z+=w[:,None]*take('<f4',r)
    assert offset==len(blob)
    if correction is not None:
        z+=correction[states>>8]
    p=(z@out)**2
    p/=p.sum(1,keepdims=True)
    law=p[:,-1:]*tail
    law[:,ids]=p[:,:-1]
    assert np.allclose(law.sum(1),1)
    return law


def compare(y,bits):
    x=design(bits)
    rows=np.arange(256)
    a=probes()
    for desc,groups in [('random',np.random.default_rng(20261216).permutation(rows).reshape(4,-1)),
                        ('blocked',rows.reshape(-1,4).T),('calibrated',rows.reshape(-1,4).T)]:
        stats=[]
        for held in groups:
            te=np.delete(held,a) if desc=='calibrated' else held
            tr=np.setdiff1d(rows,te)
            states=[te]
            for j in range(3):
                states.extend([np.array([step(int(s),token) for s in states[j]]) for token in (2654,7254)])
            assert all(np.array_equal(s,te+256*j) for j,s in enumerate(states))
            models=[]
            for mode in range(4):
                blob=pack(y,tr,x,mode)
                assert len(blob)==(46086 if mode==3 else 48646)
                errors=[]
                for j,s in enumerate(states):
                    p=read(blob,s)
                    truth=y[j,te]
                    errors.append(np.stack([abs(p-truth).sum(1)/2,p.argmax(1)==truth.argmax(1)]))
                models.append(errors)
            stats.append(models)
        allstats=np.concatenate(stats,axis=-1)
        print(desc,"independent / by depth / shared levels (48646 B) / dense int8 (46086 B)")
        for row in allstats:
            print("TV",np.round([e[:,0].mean() for e in (row[:1],row[1:3],row[3:])],6),
                  "top",int(row[:,1].sum()),"of",row[:,1].size,
                  "worst",round(float(row[:,0].max()),5),"above .25",int((row[:,0]>.25).sum()))
