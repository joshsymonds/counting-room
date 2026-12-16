"""Rebuild the grid directly from its cells. All coordinates are in thousandths."""
from itertools import combinations, product
from math import isqrt

SCALE = 10**10
ONE = 1000
# Terminal coordinates and hub offset, in the order used by certificate().
SMALL = (1138, -3043, 2451, -1837, 1246, 973, -2168, 953, 949)
ORIGINAL = (2000, -7750, 5320, -4560, 2750, 950, -5680, 875, 875)
LARGE = (2021, -7734, 5307, -4550, 2747, 947, -5665, 891, 876)


def distance(p, q, upper):
    """Enclose SCALE times the actual distance, rounding outwards."""
    square = sum((x - y)**2 for x, y in zip(p, q)) * (SCALE // ONE)**2
    root = isqrt(square)
    return root + int(upper and root*root < square)


def certificate(parameters):
    a, b, u, v, p, q, r, s, z = parameters
    tour = [(b,b), (s,r), (u,v), (p,q), (a,a), (q,p), (v,u), (r,s)]
    perimeter = sum(distance(x, y, True) for x, y in zip(tour, tour[1:] + tour[:1]))
    assert perimeter >= 4*SCALE
    lengths = rows = columns = 0
    counts = [0]*4
    for x, y in combinations(product(range(3), repeat=2), 2):
        if x[0] == y[0] or x[1] == y[1]:
            continue
        row = (x[0] == 0) != (y[0] == 0)
        col = (x[1] == 0) != (y[1] == 0)
        counts[2*row+col] += 1
        if not row and not col:
            continue
        ends = []
        for i, j in (x, y):
            if row and col:
                k = {(True, True): 0, (True, False): 6,
                     (False, True): 2, (False, False): 4}[i == 0, j == 0]
            elif row:
                k = 7 if i == 0 else 3
            else:
                k = 1 if j == 0 else 5
            ends.append(tour[k])
            rows += distance((-ONE if i == 0 else ONE, z), tour[k], True)
            columns += distance((z, -ONE if j == 0 else ONE), tour[k], True)
        lengths += distance(*ends, False)
    assert counts == [2, 4, 4, 8]
    assert rows == columns
    return lengths, rows, perimeter


def check():
    # Lower bound (lengths - rows) L / 2 - (perimeter / 4 - 1).
    w, m, h = certificate(SMALL)
    assert w - m >= 2*879*SCALE//100 and h <= 4*444*SCALE//100
    # 0.79 log2(21) > 3.44
    assert 21**79 > 2**344
    # Original PR placement. The steeper slope helps for some larger alphabets.
    w, m, h = certificate(ORIGINAL)
    assert w - m >= 2*932616*SCALE//100000 and h <= 4*104120445*SCALE//10000000
    w, m, h = certificate(LARGE)
    assert w >= 1782397167272 and m <= 1595886757980
    assert w - m >= 2*932552*SCALE//100000 and h <= 4*1039226*SCALE//100000
    # log2(485200000) >= 28.854 and 0.32552 * 28.854 > 9.39226
    assert 485200000**500 >= 2**14427 and 32552*28854 > 939226*1000


if __name__ == "__main__":
    check()
    print("All three polygon certificates passed.")
