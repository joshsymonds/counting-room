"""Independent scalar substitutions. These tests have no role in the Lean proof."""
from itertools import combinations, product
from collections import Counter
from math import comb


def wires():
    cells = list(product(range(3), repeat=2))
    edges = [(a, b) for a, b in combinations(cells, 2) if a[0] != b[0] and a[1] != b[1]]
    assert len(edges) == 18
    assert Counter(v for edge in edges for v in edge) == {v: 4 for v in cells}
    for i, j in cells:
        def name(v):
            return "ABCD"[2 * (v[0] != i) + (v[1] != j)]
        assert Counter("".join(sorted(map(name, edge))) for edge in edges) == dict(
            AD=4, BC=4, BD=4, CD=4, DD=2)


def down(x):
    return x - x % 16


def test(m, z, d, ell, x, t, *, omit=None, all_graphs=False):
    # Use c=0 in these examples. Evaluate gains before collecting coefficients.
    e = z - m
    A = e - d
    B3 = 2*A - d
    g, w = 3*z-ell-x, x+z-256
    assert 0 <= d <= A and 0 <= ell <= down(A) and 0 <= x <= 256 and m <= min(85, t)
    assert g <= down(B3)
    if omit != 'joint':
        assert 2*(down(B3)-g) >= -down(-ell)-ell
    u, v, r, s, f = (16 * -((256-x-i*z)//(16*i)) for i in range(1, 6))
    if omit != 'concavity':
        r = max(r, (v+s)//2, (2*v+f)//3)
    apart = v - 2*e - 2*A + 2*g
    gains = [u-e-3*A+2*g, apart, v-e-5*A+3*d+2*w]
    assert t >= 3*max(gains)-ell-g+3*d
    assert t >= r-e-2*B3+2*x-256
    selected = {0: 10, 1: 10, 2: 8, 3: 7, 4: 6, 5: 5, 6: 6, 7: 5}.get(d, 4)
    graph = star = 0
    for k in range(1, 16):
        star += ell-down((k-1)*d)
        graph += star-down(comb(k, 2)*d)
        assert graph <= 256
        if k+1 == selected or (all_graphs and k+1 <= 12):
            bill = comb(k+1, 2)*d
            assert graph-bill <= t
            rebate = graph-bill-down(bill)
            assert rebate+m <= t
            if omit != 'mixed':
                assert max(0, rebate)+apart <= t
            if all_graphs:
                assert max(0, rebate)+max(gains) <= t


def main():
    wires()
    # Parameters in the order m, z, d, ell, x, t. Identical halves at cost 388.
    test(62, 112, 2, 8, 255, 128, all_graphs=True)
    # All tests except stationarity. The two dimensions sum to 256.
    test(62, 106, 8, 31, 224, 124)
    test(63, 113, 4, 16, 251, 132)
    pairs = {
        'mixed': ((62, 114, 8, 31, 238, 120), (63, 113, 4, 16, 251, 132)),
        'concavity': ((63, 104, 6, 24, 228, 127),)*2,
        'joint': ((62, 106, 8, 31, 223, 122), (63, 105, 6, 24, 228, 130)),
    }
    for omit, (p, q) in pairs.items():
        test(*p, omit=omit)
        test(*q, omit=omit)
        assert p[-1]+q[-1] < 256 and p[0]+q[0] >= 125
        print(f"Omitting {omit} admits scalar cost {512-p[0]-q[0]}")
    print("Wire counts, scalar barrier and equality checks passed")


if __name__ == "__main__":
    main()
