"""Nonlinear finite state obstruction from simultaneous output tests."""
import numpy as np

SCALE=1<<40


def dyadic(y):
    # Sum of the integer counts is exactly SCALE. Bound any discrepancy to stored rows.
    p=y.astype(float)
    cum=p.cumsum(1)
    q=np.rint(SCALE*cum/cum[:, -1:]).astype('i8')
    counts=np.diff(q,axis=1,prepend=0)
    assert counts.min()>=0 and np.all(counts.sum(1)==SCALE)
    return counts,abs(counts/SCALE-p).sum(1).max()/2


def pack(dist,threshold):
    # Clique in the incompatibility graph. Greedy, no optimality claim.
    edges=dist>threshold
    active=np.ones(len(edges),bool)
    chosen=[]
    while active.any():
        node=np.argmax(np.where(active,edges[:,active].sum(1),-1))
        chosen.append(node)
        active &= edges[node]
    assert edges[np.ix_(chosen,chosen)].sum()==len(chosen)*(len(chosen)-1)
    return chosen


def study(y):
    n=y.shape[1]
    lower=[]
    upper=[]
    err=[]
    for p in y:
        counts,e=dyadic(p)
        err.append(e)
        ids=np.argsort(-counts.sum(0))[:256]
        core=counts[:,ids]
        tail=SCALE-core.sum(1)
        diff=np.array([abs(core-row).sum(1) for row in core])
        lower.append(diff+abs(tail[:,None]-tail))
        upper.append(diff+tail[:,None]+tail)
    print("max TV discrepancy to stored",max(err))
    assert max(err)<1.e-7
    lo=np.stack(lower)
    joint=lo.max(0)
    gap(y,lo)
    np.fill_diagonal(upper[0],2*SCALE)
    for tol in (0,.01,.025,.05,.10,.15):
        threshold=int(4*SCALE*tol)
        single=[len(pack(m,threshold)) for m in lo]
        print(tol,"suffix packings",single,"joint",len(pack(joint,threshold)))
    # All seven outputs are deterministic functions of the post-prefix state.
    # Find large splits among pairs with certified similar immediate output.
    scores=joint-upper[0]
    a,b=np.unravel_index(scores.argmax(),scores.shape)
    suffix=int(lo[:,a,b].argmax())
    print("pair",int(a),int(b),"suffix",suffix,"bounds",
          upper[0][a,b]/(2*SCALE),joint[a,b]/(2*SCALE))
    ds=[]
    for p in y:
        rows,_=dyadic(p[[a,b]])
        ds.append(abs(rows[0]-rows[1]).sum()/(2*SCALE))
    print("pair TV",np.round(ds,6))
    assert ds[0]<=upper[0][a,b]/(2*SCALE) and ds[suffix]>=joint[a,b]/(2*SCALE)
    # A permutation lookup needs only log2 n bits of state on this toy family.
    eye=np.eye(n,dtype=int)
    assert len(pack((1-eye)*2*SCALE,SCALE))==n


def matching(m):
    # Each matched pair can use its midpoint distribution for this suffix.
    m=m.copy()
    np.fill_diagonal(m,False)
    pairs=[]
    while m.any():
        degree=m.sum(0)
        i=np.where(degree,degree,len(m)+1).argmin()
        j=np.where(m[i],degree,len(m)+1).argmin()
        assert i!=j and m[i,j]
        pairs.append((i,j))
        m[[i,j],:]=False
        m[:,[i,j]]=False
    return pairs


def gap(y,lo):
    # Refine every close edge, retaining a lower bound on far edges.
    exact=lo.copy()
    n=len(y[0])
    for s,p in enumerate(y):
        rows,_=dyadic(p)
        for i in range(n):
            ids=np.flatnonzero(lo[s,i,:i]<=int(.28*SCALE))
            ds=abs(rows[i]-rows[ids]).sum(1)
            assert np.all(ds>=lo[s,i,ids])
            exact[s,i,ids]=exact[s,ids,i]=ds
    for tol in (.035,.040,.045,.050,.055,.060,.062,.064,.066,.068,.070):
        bound=int(4*SCALE*tol)
        # Round a margin of 1e-6 TV away from both thresholds.
        margin=1<<22
        graph=exact.max(0)
        common=pack(graph,bound+margin)
        separate=[]
        for s,d in enumerate(exact):
            pairs=matching(d<=bound-margin)
            assert len({i for pair in pairs for i in pair})==2*len(pairs)
            assert all(d[i,j]<=bound-margin for i,j in pairs)
            cost=n-len(pairs)
            # A triple can use its centroid if every sum of distances
            # to the other two is <= 3*epsilon. Try cheap triples first.
            used=set()
            groups=[]
            edges=np.argwhere(np.triu(d<=(bound-margin)*3//4,1))
            for i,j in sorted(edges,key=lambda x:d[tuple(x)]):
                if i in used or j in used:
                    continue
                sums=np.maximum(d[i]+d[j],np.maximum(d[i],d[j])+d[i,j])
                ok=np.flatnonzero(2*sums<=3*(bound-margin))
                options=[k for k in ok if k not in used and k!=i and k!=j]
                if options:
                    k=min(options,key=lambda k:sums[k])
                    group=[i,j,k]
                    assert 2*d[np.ix_(group,group)].sum(1).max()<=3*(bound-margin)
                    groups.append(group)
                    used.update(group)
            free=np.array([i for i in range(n) if i not in used])
            rest=matching(d[np.ix_(free,free)]<=bound-margin)
            groups.extend([[free[i],free[j]] for i,j in rest])
            if cost<len(groups)+len(free)-2*len(rest):
                groups=list(map(list,pairs))
            unused=set(range(n))-{i for group in groups for i in group}
            groups.extend([[i] for i in sorted(unused)])
            assert sorted(i for group in groups for i in group)==list(range(n))
            if tol==.064:
                # Reconstruct and check every decoded centroid against every
                # full dyadic law, without using the distance screen.
                rows,_=dyadic(y[s])
                for group in groups:
                    m=len(group)
                    err=abs(m*rows[group]-rows[group].sum(0)).sum(1).max()
                    assert 1000*int(err)<=2*64*m*SCALE
            separate.append(len(groups))
        if tol==.064:
            assert max(separate)<=128<len(common)
            assert np.all(graph[np.ix_(common,common)][~np.eye(len(common),dtype=bool)]>bound+margin)
        print("gap",tol,len(common),separate,len(common)-max(separate))
