"""Try to close one state update instead of paying for seven suffix readers."""
import numpy as np
from itertools import combinations


def design(bits):
    b=1.-2.*bits.astype(float)
    return np.stack([b[:,i].prod(1) for d in range(4)
                     for i in combinations(range(8),d)],axis=1)


def affine(x):
    return np.concatenate([x,np.ones((*x.shape[:-1],1),dtype=x.dtype)],axis=-1)


def fit(x,z):
    # Minimum-norm regression, keeping the small constant in affine fits.
    return np.linalg.lstsq(x,z,rcond=1.e-8)[0].astype('f')


def compare(y,tr,te,x,k=128,r=16):
    # Select common vocabulary and conditional tail on training rows alone.
    avg=sum(p[tr].mean(0,dtype=float) for p in y)/7
    idx=np.argsort(-avg)[:k].astype('<u2')
    tail=avg.copy()
    tail[idx]=0
    tail=(tail/tail.sum()).astype('f')
    def aggregate(subset):
        a=y[:,subset[:,None],idx].astype(float)
        return np.sqrt(np.concatenate((a,np.maximum(0,1-a.sum(2,keepdims=True))),axis=2))
    a=aggregate(tr)
    allrows=a.reshape(-1,k+1)
    out=np.linalg.eigh(allrows.T@allrows)[1][:,-r:].T.astype('f')
    z=a@out.T
    # Keep lower degrees first when one conjunction is missing.
    keep=[]
    for i in range(x.shape[1]):
        if np.linalg.matrix_rank(x[tr][:,keep+[i]])>len(keep):
            keep.append(i)
    def prefix(target):
        coeff=np.zeros((x.shape[1],r),dtype='f')
        coeff[keep]=fit(x[tr][:,keep],target)
        return x[te].astype('f')@coeff
    root=prefix(z[0])
    # Fit a common affine update per token, either at root only or both depths.
    pred={}
    for parents in (1,3):
        child=np.arange(parents)*2+1
        mats=[fit(affine(z[:parents].reshape(-1,r)),z[child+t].reshape(-1,r)) for t in (0,1)]
        states=[root]
        for i in range(3):
            states.extend([affine(states[i])@m for m in mats])
        pred["root edges" if parents==1 else "all edges"]=np.stack(states)@out
    # Pay once for a shared state, buy a separate translation for each edge.
    mu=z.mean(1).astype('f')
    centered=z-mu[:,None]
    A=[fit(centered[:3].reshape(-1,r),centered[t+1::2].reshape(-1,r)) for t in (0,1)]
    rows=[root-mu[0]]
    for i in range(3):
        rows.extend([rows[i]@m for m in A])
    pred["centered"]=(np.stack(rows)+mu[:,None])@out
    pred["offset only"]=(root[None]-mu[0]+mu[:,None])@out
    pred["polynomial"]=np.stack([x[te].astype('f')@fit(x[tr],u) for u in z])@out
    pred["ordered poly"]=np.stack([prefix(u) for u in z])@out

    # State is a code for (now, after red, after blue). Stack all three
    # internal node types before forming one cut. A leaf lacks successors.
    stacks=np.stack([np.hstack([z[i],z[2*i+1],z[2*i+2]]) for i in range(3)])
    M=stacks.reshape(-1,3*r)
    R=np.linalg.eigh(M.T@M)[1][:,-r:].T.astype("f")
    states=stacks@R.T
    read=R[:,:r]
    init=prefix(states[0])
    updates=[]
    for t in (0,1):
        # A single update A fitted to match full next states at depth 1
        # and only the visible emission A*read at depth 2.
        # Diagonalize read*read^T so this separates by output coordinate.
        U,D,Vt=np.linalg.svd(read.astype(float),full_matrices=False)
        X=affine(states[0])
        F=affine(states[1:].reshape(-1,r))
        Y=states[1+t]@U
        G=z[3+t::2].reshape(-1,r)@Vt.T
        cols=[fit(np.vstack((X,d*F)),np.r_[Y[:,i],G[:,i]]) for i,d in enumerate(D)]
        updates.append((np.stack(cols,axis=1)@U.T).astype('f'))
    rollout=[init]
    for i in range(3):
        rollout.extend([affine(rollout[i])@m for m in updates])
    pred["predictive"] = np.stack(rollout)@(read@out)
    # Let the update see the exact training-target state on held rows only
    # for this intervention. This isolates closure from prefix learning.
    true=aggregate(te)@out.T
    oracle=[np.hstack(true[:3])@R.T]
    for i in range(3):
        oracle.extend([affine(oracle[i])@m for m in updates])
    pred["oracle init"]=np.stack(oracle)@(read@out)
    pred["cell lookup"]=aggregate(te).astype('f')
    constant=[p[tr].mean(0) for p in y]
    stats={}
    for label in [*pred,"mean","sparse16","sparse32"]:
        keys=[]
        for j in range(7):
            if label.startswith("sparse"):
                # Optimistic lookup needs the true rows. Normalize the mean on their complement.
                truth=y[j,te]
                count=int(label[6:])
                ids=np.argpartition(-truth,count,axis=1)[:,:count]
                key=(np.arange(len(truth))[:,None],ids)
                p=np.broadcast_to(avg.astype('f'),truth.shape).copy()
                p[key]=0
                p*=(1-truth[key].sum(1,keepdims=True))/p.sum(1,keepdims=True)
                p[key]=truth[key]
            elif label=="mean":
                p=np.broadcast_to(constant[j],(len(te),len(tail)))
            else:
                q=pred[label][j]**2
                q/=q.sum(1,keepdims=True)
                p=q[:,-1:]*tail
                p[:,idx]=q[:,:-1]
            assert np.allclose(p.sum(1),1)
            truth=y[j,te]
            keys.append(np.stack([np.abs(truth-p).sum(1)/2,truth.argmax(1)==p.argmax(1)]))
        stats[label]=np.array(keys)
    return stats


def experiment(y):
    from law import BITS
    x=design(BITS)
    rows=np.arange(256)
    for name,folds in [("random",np.random.default_rng(20261216).permutation(rows).reshape(4,-1)),
                       ("noun-preposition",rows.reshape(-1,4).T)]:
        stats=[compare(y,np.setdiff1d(rows,te),te,x) for te in folds]
        print(name,"mean TV, top matches per depth and worst TV")
        for key in stats[0]:
            s=np.concatenate([e[key] for e in stats],axis=2)
            print(key,[(round(float(block[:,0].mean()),5),int(block[:,1].sum()))
                       for block in (s[:1],s[1:3],s[3:])],round(float(s[:,0].max()),5))
