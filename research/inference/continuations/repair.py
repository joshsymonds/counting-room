"""A degree-ordered repair that vanishes on all original training rows."""
import numpy as np
from closure import design,fit,affine


def probes():
    # Six different nonconstant characters on a three-bit cube.
    j=np.arange(8)
    a=np.array([[int(t&i).bit_count()%2 for i in range(1,7)] for t in j])
    return a@(1<<np.arange(5,-1,-1))


def measure(y,bits):
    X=design(bits)
    U=affine(1.-2.*bits[::4,:6].astype(float))
    fixed=probes()
    assert np.array_equal(U[fixed].T@U[fixed],8*np.eye(7))
    print("anchor design",fixed)
    rng=np.random.default_rng(53)
    stats={}
    for fold in range(4):
        test=np.arange(fold,256,4)
        train=np.setdiff1d(np.arange(256),test)
        keep=[]
        for j in range(X.shape[1]):
            if np.linalg.matrix_rank(X[train][:,keep+[j]])>len(keep):
                keep.append(j)
        assert len(keep)==86
        # Solve for the exact null directions in the Walsh coordinate ring.
        selector=(bits[:,6]==fold//2)&(bits[:,7]==fold%2)
        Z=selector[:,None]*affine(1.-2.*bits[:,:6].astype(float))
        lift=X.T@Z/256
        assert np.array_equal(X@lift,Z) and np.array_equal(Z[test],U)
        mean=sum(p[train].mean(0,dtype=float) for p in y)/7
        idx=np.argsort(-mean)[:128].astype('u2')
        mean[idx]=0
        tail=(mean/mean.sum()).astype('f')
        a=y[:,:,idx].astype(float)
        a=np.sqrt(np.concatenate((a,np.maximum(0,1-a.sum(2,keepdims=True))),axis=2))
        gram=sum(p[train].T@p[train] for p in a)
        out=np.linalg.eigh(gram)[1][:,-16:].T.astype('f')
        target=(a@out.T).transpose(1,0,2).reshape(256,-1)
        base=np.zeros((93,112),float)
        base[keep]=fit(X[train][:,keep],target[train])
        residual=target[test]-X[test]@base
        def report(key,coeff,ids):
            ev=np.setdiff1d(np.arange(64),ids)
            pred=((X[test[ev]].astype('f')@coeff.astype('f')).reshape(-1,7,16)@out)**2
            pred/=pred.sum(2,keepdims=True)
            vals=[]
            for i in range(7):
                p=pred[:,i,-1:]*tail
                p[:,idx]=pred[:,i,:-1]
                truth=y[i,test[ev]]
                vals.append([np.abs(p-truth).sum(1).mean()/2,
                             (p.argmax(1)==truth.argmax(1)).mean()])
            stats.setdefault(key,[]).append(np.array(vals))
        for t in range(9):
            ids=fixed if t==0 else rng.choice(64,8,replace=False)
            name="design" if t==0 else "random"
            report(name+" no repair",base,ids)
            offset=np.zeros((7,112))
            offset[-1]=residual[ids].mean(0)
            report(name+" constant",base+lift@offset,ids)
            repair=fit(U[ids],residual[ids])
            assert np.allclose(X[train]@(lift@repair),0,atol=1.e-9)
            report(name+" joint",base+lift@repair,ids)
            more=np.r_[train,test[ids]]
            report(name+" refit",fit(X[more],target[more]),ids)
            if t==0:
                # One intercept and six signed effects reused across suffixes.
                common=np.tile(repair.reshape(7,7,16).mean(1),(1,7))
                report("design tied",base+lift@common,ids)
                report("design root reused",base+lift@np.tile(repair[:,:16],(1,7)),ids)
    print("TV and top agreement root, one, two; each test omits all eight probes")
    for k,errors in stats.items():
        a=np.mean(errors,axis=0)
        print(k,np.round(np.r_[a[0],a[1:3].mean(0),a[3:].mean(0)],5))
