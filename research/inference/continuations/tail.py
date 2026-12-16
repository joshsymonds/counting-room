"""Fixed trained cube vs changed articles. Charge sparse tail codes explicitly."""
import numpy as np
import struct
from law import teacher,WORDS,BITS
from sparse import pack,read,design,HEADER,VOCAB


def variants(blob):
    offset=HEADER.size+256
    raw=np.frombuffer(blob,'u1',VOCAB,offset=offset)
    p=np.where(raw==0,0,np.exp2((raw.astype(float)-255)/8))
    p/=p.sum()
    core=blob[:offset]+blob[offset+VOCAB:]
    yield 'log8',blob
    for size in (256,1024,4096):
        # Equal-mass midpoint samples. The coded words themselves are token IDs.
        code=np.searchsorted(p.cumsum(),(np.arange(2*size)+.5)/(2*size)).astype('<u2').tobytes()
        yield 'quantile',struct.pack('<HH',1,size)+code+core
        # Keep the heaviest corrections. Both retained weights and IDs cost two bytes.
        selected=np.argsort(-p)[:size]
        code=selected.astype('<u2').tobytes()+p[selected].astype('<f2').tobytes()
        yield 'top',struct.pack('<HH',2,size)+code+core


def decode(blob,states,template=0):
    if blob[:4]==b'CR01':
        return read(blob,states)
    kind,size=struct.unpack_from('<HH',blob)
    code=blob[4:4+4*size]
    core=blob[4+4*size:]
    correction=None
    if kind==3:
        correction=np.frombuffer(core,'<f4',112).reshape(7,16)*template
        core=core[448:]
    ids=np.frombuffer(core,'<u2',128,offset=HEADER.size)
    if kind==1:
        q=np.bincount(np.frombuffer(code,'<u2'),minlength=VOCAB).astype(float)
    else:
        ix=np.frombuffer(code,'<u2',size)
        vals=np.frombuffer(code,'<f2',size,2*size).astype(float)
        q=np.full(VOCAB,max(0,1-vals.sum())/(VOCAB-size-len(ids)))
        q[ids]=0
        q[ix]=vals
    return read(core,states,q/q.sum(),correction)


def calibrate(payload,new,anchors):
    # One fixed offset in the original output frame per suffix.
    kind,size=struct.unpack_from('<HH',payload)
    assert kind==2
    off=4+4*size
    core=payload[off:]
    ids=np.frombuffer(core,'<u2',128,HEADER.size)
    pos=HEADER.size+256
    scales=np.frombuffer(core,'<f2',16,pos).astype('f')
    out=scales[:,None]*np.frombuffer(core,'i1',16*129,pos+32).reshape(16,129)
    p=new[:,anchors[:,None],ids].astype(float)
    y=np.sqrt(np.concatenate((p,np.maximum(0,1-p.sum(2,keepdims=True))),axis=2))
    # Reconstruct the linear states directly from the emitted int8 coefficients.
    pos+=32+16*129
    scales=np.frombuffer(core,'<f2',651,pos).astype('f')
    coeff=scales[:,None]*np.frombuffer(core,'i1',651*16,pos+1302).reshape(651,16)
    z=design(BITS[anchors])@coeff.reshape(7,93,16)
    delta=(y@out.T-z).mean(1).astype('<f4')
    return struct.pack('<HH',3,size)+payload[4:off]+delta.tobytes()+core


def challenge(y,new):
    rows=np.arange(256)
    x=design(BITS)
    stats={}
    between=[]
    # Train on the original 192 prompts plus eight designed anchors per fold.
    from repair import probes
    for group in rows.reshape(-1,4).T:
        te=np.delete(group,probes())
        tr=np.setdiff1d(rows,te)
        blob=pack(y,tr,x,3)
        variants_here=list(variants(blob))
        top=next(v for label,v in variants_here if label=='top' and len(v)==18186)
        # Disjoint from every held complement, same eight prefixes across folds.
        anchors=4*probes()
        assert not np.intersect1d(te,anchors).size
        variants_here.append(('template',calibrate(top,new,anchors)))
        for j in range(7):
            between.extend(abs(y[j,te]-new[j,te]).sum(1)/2)
            for label,payload in variants_here:
                size=len(payload)
                for title,truth in [('original',y[j,te]),('new',new[j,te])]:
                    p=decode(payload,te+(j<<8),int(title=='new'))
                    assert np.allclose(p.sum(1),1)
                    tv=abs(p-truth).sum(1)/2
                    stats.setdefault((title,label,size),[]).append(np.stack([tv,p.argmax(1)==truth.argmax(1)]))
    print("teacher TV",np.mean(between),"blind lower bound",np.mean(between)/2)
    for key,val in sorted(stats.items()):
        d,hit=np.concatenate(val,axis=1)
        print(*key,"mean/worst TV, top of 1568",round(d.mean(),6),round(d.max(),6),int(hit.sum()))


if __name__=="__main__":
    template=WORDS.replace(" a red/"," the red/").removesuffix("the")+"her"
    print(template,flush=True)
    challenge(teacher(),teacher(template))
