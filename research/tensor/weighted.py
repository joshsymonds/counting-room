"""Parallel layers, the last vanishing moment and the first nonvanishing moment."""
from functools import reduce
from operator import xor
from random import Random


def total(values):
    return reduce(xor, values, 0)


def verify(q, modulus):
    def multiply(a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            a <<= 1
            if a & q:
                a ^= modulus
            b >>= 1
        return out

    field = range(q)
    mul = [[multiply(a, b) for b in field] for a in field]
    assert all(sorted(row) == list(field) for row in mul[1:])
    inv = [0] + [row.index(1) for row in mul[1:]]

    def prod(seq):
        return reduce(lambda a, b: mul[a][b], seq, 1)

    M = q // 8
    k = M // 2 - 1
    rng = Random(q)
    layers = rng.sample(range(1, q), k)
    A = [prod(1 ^ mul[x][inv[a]] for a in range(1, q) if a not in layers) for x in field]
    erase = [prod(1 ^ mul[x][inv[a]] for a in layers) for x in field]
    assert [mul[a][b] for a, b in zip(A, erase)] == [1] + [0]*(q-1)
    weights = [[mul[A[a]][prod(mul[x ^ b][inv[a ^ b]] for b in layers if a != b)]
                for a in layers] for x in field]
    powers = [[prod([x]*r) for x in field] for r in range(k+1)]
    assert [total(mul[z][a] for z, a in zip(row, A)) == 0 for row in powers] == [True]*k + [False]
    # Check every formal line-parameter degree that could occur in a weighted term.
    for base, stride in ((4*(M-1), 1), (4*(q-M), M)):
        assert all(not (s+r) or (s+r) % (q-1)
                   for s in range(0, base+1, stride) for r in range(2*k-1))

    B, C = ([prod([x]*power) for x in field] for power in (M-1, q-M))
    assert total(B) == total(C) == 0
    assert total(mul[b][c] for b, c in zip(B, C)) == 1

    def K(d, e):
        return (mul[prod(B[x] for x in d)][prod(C[x] for x in e)] ^
                mul[prod(C[x] for x in d)][prod(B[x] for x in e)])

    def affine(y, t, d):
        return tuple(a ^ mul[t][b] for a, b in zip(y, d))

    def Y(x, y, v, u):
        z = mul[A[x]][total(K(d, e) for d in v for e in v if d < e)]
        if u:
            for a, w in zip(layers, weights[x]):
                for d in v:
                    e = tuple(mul[inv[a]][h] for h in affine(y, x ^ a, d))
                    z ^= mul[w][K(d, e)]
        return z

    def point():
        return tuple(rng.choices(field, k=4))

    for trial in range(32):
        x, y, a, d = rng.choice(field), point(), rng.choice(field) if trial % 2 else 0, point()
        v = {point() for _ in range(3)}
        u = trial // 2 % 2
        values = [Y(x ^ mul[t][a], affine(y, t, d), v, u) for t in field]
        for row in powers[:k]:
            assert total(mul[z][b] for z, b in zip(values, row)) == 0
        for s in range(1, q):
            z = v | {d} if trial % 2 else v
            h = tuple(mul[s][b] for b in d)
            assert Y(s, h, z, u) == Y(s, h, z ^ {d}, u ^ (s in layers))
    print('field, degree threshold, weighted line tests, flips', q, k, 32*k, 32*(q-1))


if __name__ == '__main__':
    verify(64, 0b1000011)
    verify(128, 0b10000011)
