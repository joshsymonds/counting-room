"""Check exact solution-cover barriers for one-export rings of pentagons."""
from itertools import combinations, permutations, product
from collections import Counter

# p[0] exports to slot 0 of next cell. p[i] -> i internally for i>0.
A = (4, 2, 3, 1, 0), 15
B = (2, 4, 3, 1, 0), 31


def edge(e):
    return (1 << e) | (1 << ((e+1) % 5))


def rows(p,c):
    assert sorted(p)==list(range(5))
    assert all(not (edge(p[i]) >> i & 1) for i in range(1,5))
    out = set()
    for x in range(32):
        z = sum(int(not edge(e) & ~(x^c))<<i for i,e in enumerate(p))
        if (x^z)&30==0:
            out.add(x | ((z&1)<<5))
    return out


def majority(a,b,c):
    return (a&b)|(a&c)|(b&c)


def closed(S):
    return all(majority(*t) in S for t in combinations(S,3))


def direct(cells):
    n = 5*len(cells)
    graph = [None]*n
    for j,(p,c) in enumerate(cells):
        for i,e in enumerate(p):
            h = (5*j+(i or 5))%n
            graph[h] = tuple((5*j+k,(c>>k)&1) for k in (e,(e+1)%5))
    return {x for x in range(1<<n)
            if all((x>>i)&1 == all((x>>v)&1 != s for v,s in pair)
                   for i,pair in enumerate(graph))}


def main():
    a,b = rows(*A),rows(*B)
    assert a=={9,3,2,56,52} and b=={24,9,6,5}
    pairs = {(u&31)|(v<<5) for u in a if not u&1 for v in b if u>>5==v&1}
    hard = {2|(24<<5),2|(6<<5),24|(9<<5),20|(9<<5)}
    assert len(pairs)==6 and hard<=pairs
    assert all(majority(*triple) not in pairs for triple in combinations(hard,3))
    assert all(closed({x for x in pairs if x>>5&1==v}) for v in (0,1))
    for k in (1,2):
        predicted = {sum(x<<(10*i) for i,x in enumerate(t)) for t in product(pairs,repeat=k)}
        assert predicted==direct([A,B]*k)
        print('pairs, models, hard subset, cover size',k,len(predicted),4**k,2**k)
    counts = Counter()
    for p in permutations(range(5)):
        if any(edge(p[i])>>i&1 for i in range(1,5)):
            continue
        for c in range(32):
            T = rows(p,c)
            for i,j in product(range(2),repeat=2):
                S = {x for x in T if x&1==i and x>>5==j}
                assert closed(S)
                if c==31 and i<j:
                    assert not S
            counts[c==31]+=1
    assert counts=={True:19,False:589}
    print('fixed-boundary tables checked',4*sum(counts.values()))


if __name__=='__main__':
    main()
