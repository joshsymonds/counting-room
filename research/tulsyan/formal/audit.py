"""Exhaust the high-score part of the integer relaxation. Standard library only."""
from itertools import combinations, product
from collections import Counter


def wire_check():
    cells = list(product(range(3), repeat=2))
    edges = [(u, v) for u, v in combinations(cells, 2) if all(x != y for x, y in zip(u, v))]
    for i, j in cells:
        def label(u):
            return "ABCD"[2*(u[0] != i) + (u[1] != j)]
        kinds = Counter("".join(sorted((label(u), label(v)))) for u, v in edges)
        assert kinds == dict(AD=4, BC=4, BD=4, CD=4, DD=2)


def down(x):
    return 16*(x//16)


def candidates(m):
    # Pair and triple imply 3m <= 256. Unrounded seven and triple
    # imply 20m + 6e <= 1792. Also 0 <= d <= e.
    for e in range((1792-20*m)//6 + 1):
        z = m + e
        for d in range(e+1):
            a = down(2*e-3*d)
            b = down(3*e-5*d)
            lo = max(0, 3*z-256-a, 4*z-256-a-b)
            hi = down(e-d)
            if lo > hi:
                continue
            loss = [sum(down(i*d) for i in range(k)) for k in range(16)]
            for l in range(lo, hi+1):
                if any(k*l > z+loss[k] for k in (7, 8, 15)):
                    continue
                if -down(-l) > l+2*(256+l+a+b-4*z):
                    continue
                t = max(2*m-l+d, m+5*(l-d)-loss[6], m+7*(l-d)-loss[8])
                yield (t, e, d, l)


def audit():
    rows = {m: list(candidates(m)) for m in range(68, 86)}
    mins = {m: min(r)[0] for m, r in rows.items() if r}
    assert mins == {68: 112, 69: 122, 70: 128, 71: 134, 72: 136}
    print("Minimum tested kernel sizes", mins)
    rem = set()
    for m, n in product(mins, repeat=2):
        if m < n or m+n < 140:
            continue
        for t, e, d, l in rows[m]:
            u = mins[n]
            if t+u > 256 or (d == 0 and m+13*l+u > 256):
                continue
            t = max(t, 3*m-l-down(2*e-3*d))
            if t+u > 256:
                continue
            assert t+u == 256
            if t % 16:
                continue
            assert 4*(m+e) == 256+l+down(2*e-3*d)+down(3*e-5*d)
            low, high = down(3*e-5*d)-e, t-m+l
            rem.add((m, n, low, high))
            assert -down(-low) > high
    assert rem == {(70, 70, 66, 74), (72, 68, 72, 72)}
    print("Final excluded intervals (scores, endpoints)", sorted(rem))


def limitation():
    # Two scalar profiles surviving all the inequalities used here at cost 373.
    # The same proposed t works across probes. No subspaces are asserted.
    example = [(70, 129, 45, 3, 14), (69, 122, 46, 4, 20)]
    for m, t, e, d, l in example:
        assert (t, e, d, l) in candidates(m)
        z = m+e
        for k in range(1, 16):
            loss = sum(down(i*d) for i in range(k))
            assert k*l <= z+loss
            assert m+(k-1)*(l-d) <= t+loss
        assert 3*m-l-down(2*e-3*d) <= t
        # Strict fourth inequality, so saturation cannot be invoked.
        assert 4*z < 256+l+down(2*e-3*d)+down(3*e-5*d)
    assert sum(p[1] for p in example) < 255
    assert 512-sum(p[0] for p in example) == 373
    print("Scalar witness at 373 checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    wire_check()
    audit()
    limitation()
