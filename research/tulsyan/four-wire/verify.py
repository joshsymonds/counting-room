"""Generate binary four-wire products and check the original table addresses."""
from itertools import product

bits = range(2)
unit = (1, 2)
directions = (1, 2, 3)


def bit(v, i):
    return (v >> i) & 1


def det(a, b):
    return bit(a, 0)*bit(b, 1) ^ bit(a, 1)*bit(b, 0)


def outer(a, b):
    return sum((b << (2*i)) for i in bits if bit(a, i))


def proj(d, v):
    p, q = [t for t in directions if t != d]
    return det(p, v)*q


def mask(n, predicate):
    return sum(int(predicate(i)) << i for i in range(n))


def verify(n, rows, cols):
    # XOR rectangles into a matrix indexed by the two matched endpoints.
    # Check the whole matrix and also recover the dimension of each paid list.
    assert all(len(row) == 3 for row in rows + cols)
    for group, bounds in [(rows, (8, 8*n, n)), (cols, (4*n, 4*n, 4))]:
        for row in group:
            assert all(0 < v < 1 << size for v, size in zip(row, bounds))
    matrix = [0]*(8*n)
    span = {}
    for k, (A, B, C) in enumerate(rows+cols):
        t = 0
        for x, i, u, w in product(bits, bits, bits, range(n)):
            src = (4*x+2*i+u)*n+w
            for X, j, U, V in product(bits, bits, bits, range(n)):
                dst = (4*X+2*j+U)*n+V
                if k < len(rows):
                    active = bit(A, 4*x+2*i+u)*bit(B, 8*w+4*j+2*X+U)*bit(C, V)
                else:
                    active = bit(A, 2*n*x+2*w+j)*bit(B, 4*V+2*i+u)*bit(C, 2*X+U)
                if active:
                    matrix[src] ^= 1 << dst
                    t |= 1 << (8*n*src+dst)
        while t and t.bit_length() in span:
            t ^= span[t.bit_length()]
        assert t
        span[t.bit_length()] = t
    assert matrix == [1 << i for i in range(8*n)]
    print(n, 'symbols, rows, columns, independent products, cells, hits:',
          len(rows), len(cols), len(span), (8*n)**2, 8*n)


def single():
    rows = [[mask(8, lambda k: bit(k, 2) != bit(k, 1) and k%2 == u),
             mask(8, lambda k: bit(k, 2) != bit(k, 1) and k%2 == u), 1]
            for u in bits]
    cols = [[9, 1 << (2*i+u), 1 << (2*i+u)] for i, u in product(bits, bits)]
    return rows, cols


def combine(parts):
    n = sum(size for size, _, _ in parts)
    rows, cols, offset = [], [], 0
    for size, left, right in parts:
        rows.extend([a, b << (8*offset), c << offset] for a, b, c in left)
        for a, b, c in right:
            high, low = divmod(a, 1 << (2*size))
            cols.append([(low | (high << (2*n))) << (2*offset), b << (4*offset), c])
        offset += size
    assert len(rows)+len(cols) == 6*n - (2*n)//7
    verify(n, rows, cols)


def seven():
    # Each input is packed in seven blocks. Bits within a block index (i,u).
    blocks = list(product(bits, directions))
    rows = []
    for r, (z, d) in enumerate(blocks):
        for u in bits:
            def output(k):
                w, j, X, U = k//8, bit(k, 2), bit(k, 1), bit(k, 0)
                b = unit[1-X]
                if w == r:
                    return bit(b, j)*(u == U)
                return (w == 6)*(j == z)*det(d, b)*bit(proj(d, unit[u]), U)
            rows.append([mask(8, lambda k: bit(k, 2) != bit(k, 1)
                              and bit(k, 0) == u), mask(56, output), 1 << r])

    # Build the 28 basis inputs and the two output factors for each.
    entries = []
    def add(m, C, L, Y):
        source = Y << 24
        for r, (z, d) in enumerate(blocks):
            if bit(m, r):
                source ^= (C[1] | (C[0] << 2)) << (4*r)
                source ^= outer(unit[z], proj(d, C[0]*bit(d, 0) ^ C[1]*bit(d, 1))) << 24
        def left(k):
            x, w, j = k//14, (k//2)%7, k%2
            return bit(L[x], j) if w == 6 else bit(m, w)*(j == x)
        right = mask(4, lambda k: bit(C[1-k//2], k%2))
        entries.append((source, mask(28, left), right))

    for r, (z, d) in enumerate(blocks):
        for v in directions:
            if v == d:
                continue
            lam = int(proj(d, v) == v)
            for s in bits:
                add(1 << r, [v*(i == s) for i in bits],
                    [lam*det(d, a)*unit[z] for a in unit], 0)
    for z, y in product(bits, unit):
        m = mask(6, lambda i: blocks[i][0] == z and det(blocks[i][1], y))
        L = []
        for b in unit:
            images = []
            for a in unit:
                h = det(a, b)*y
                for d in directions:
                    h ^= det(d, y)*det(d, b)*proj(d, a)
                images.append(h)
            assert images in ([0, 0], [1, 2])
            L.append(unit[z]*int(images == [1, 2]))
        add(m, unit, L, outer(unit[z], y))

    # Eliminate the 28 original inputs with a tag to recover each column mask.
    pivots = {}
    for j, (v, _, _) in enumerate(entries):
        tag = 1 << j
        while v and v.bit_length() in pivots:
            u, t = pivots[v.bit_length()]
            v ^= u
            tag ^= t
        assert v
        pivots[v.bit_length()] = v, tag
    assert len(pivots) == 28
    inverse = []
    for i in range(28):
        v, tag = 1 << i, 0
        while v:
            u, t = pivots[v.bit_length()]
            v ^= u
            tag ^= t
        inverse.append(tag)
    cols = [[a, mask(28, lambda i: bit(inverse[i], j)), c]
            for j, (_, a, c) in enumerate(entries)]
    return rows, cols


def four():
    """Seven row products and sixteen column products, with low address first."""
    rows = [[20,20,1],
            [40,201326632,1],
            [20,5120,2],
            [40,3221235712,2],
            [20,51642368,4],
            [40,2621440,4],
            [60,603979776,8]]
    cols = [[513,58382,4],
            [513,5121,1],
            [33345,32800,8],
            [577,32808,12],
            [33345,28704,2],
            [577,5120,3],
            [2052,16608,4],
            [2052,16400,1],
            [2180,128,12],
            [2180,16384,3],
            [35397,16416,6],
            [8208,10242,8],
            [24592,8194,12],
            [8208,9986,2],
            [24592,256,3],
            [8721,9218,6]]
    return rows, cols


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O to enable all certificate checks")
    verify(1, *single())
    verify(4, *four())
    rows, cols = seven()
    verify(7, rows, cols)
    combine([(7, rows, cols), (4, *four()), (1, *single())])
    print('rows =', rows)
    print('cols =', cols)
