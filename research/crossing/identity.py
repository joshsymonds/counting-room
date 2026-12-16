"""Integer crossing constructions. Vertex order here is x,y,u,v as in Claude."""
from collections import Counter, defaultdict
from functools import cache
from math import comb, factorial, prod

from budget import counts


def sigma(a, b):
    x, y, z = a >> 2, (a >> 1) & 1, a & 1
    p, q, r = b >> 2, (b >> 1) & 1, b & 1
    return (-1)**(x*(p+q+r) + y*(q+r) + z*r + p*y*z + x*q*z + x*y*r)


def psi(k, p, q):
    return sigma(p, q) if p ^ q == k else 0


def row(x, y, u, v):
    return sigma(x, y)*sigma(v, u) if x ^ y == v ^ u else 0


def eight_pieces(width, x, y, u, v):
    """Lemma 2. Append zeros on the right, then multiply R + T C literally."""
    if width < 1 or not all(0 <= z < 1 << width for z in (x,y,u,v)):
        raise ValueError("expected four strings of the stated positive width")
    t = (width+2)//3
    padded = [z << (3*t-width) for z in (x,y,u,v)]
    result = [1]
    for i in range(t):
        a,b,c,d = [(z >> (3*i)) & 7 for z in padded]
        r, col = row(a,b,c,d), row(a,c,b,d)
        prev, result = result, [0]*(len(result)+1)
        for j, value in enumerate(prev):
            result[j] += value*r
            result[j+1] += value*col
    return result


# Reference implementation of (47)–(55) for small instances. A partition
# is a monomial encoded as a nonincreasing tuple, including () at weight zero.
def partitions(n, cap=None):
    if n == 0:
        yield ()
    elif n > 0:
        for k in range(1, min(n, cap or n)+1):
            for rest in partitions(n-k, k):
                yield (k,) + rest


def remove(parts, k):
    i = parts.index(k)
    return parts[:i]+parts[i+1:]


@cache
def mode(a, src, dst):
    """Entry of a[weight(dst)-weight(src)], normal ordering by (O2)."""
    if not a:
        return int(src == dst)
    n, rest = a[0], a[1:]
    creates = sum(comb(l-1, n-1)*mode(rest, src, remove(dst, l))
                  for l in set(dst) if l >= n)
    destroys = sum((-1)**(n-1)*comb(k+n-1, n-1)*k*mult*mode(rest, remove(src,k), dst)
                   for k, mult in Counter(src).items())
    return creates + destroys


@cache
def a_poly(mu):
    terms = {(): 1}
    for n in mu:
        out = defaultdict(int)
        for parts, value in terms.items():
            for j in range(1, n+1):
                key = tuple(sorted(parts+(j,), reverse=True))
                out[key] += value*(-1)**(n-1)*comb(n,j)
        terms = out
    return terms


@cache
def b_scale(mu):
    z = prod(k**r * factorial(r) for k,r in Counter(mu).items())
    return factorial(sum(mu)) // z


def alternating(n, first, last):
    """Truncated signed binomial sum, including empty and full ranges."""
    def partial(i):
        return (-1)**i * comb(n-1, i) if 0 <= i < n else 0
    return partial(last)-partial(first-1) if first <= last else 0


@cache
def combined_a(mu, src, dst, j, lo, hi):
    h = sum(mu)
    return sum(value*mode(a, src, dst)*alternating(h+sum(a), j-hi, j-lo)
               for a, value in a_poly(mu).items())


class Graded:
    """Lazy exact factors for a consecutive interval of Appendix B shifts."""
    def __init__(self, width):
        self.width = width
        self.h, _ = counts(width)
        self.labels = list(partitions(self.h))[:1 << width]
        self.scale = factorial(self.h)

    def indices(self, lo, hi, column=False):
        if not -2*self.h <= lo <= hi <= 2*self.h:
            raise ValueError("invalid interval")
        if column:
            lo, hi = -hi, -lo
        for e in range(max(0,lo), 2*self.h+hi+1):
            yield from partitions(e)

    def factors(self, lo, hi, x, y, u, v, state, column=False):
        a, src, dst, b = (self.labels[i] for i in (x,y,u,v))
        e = sum(state)
        if column:
            return (combined_a(a, state, dst, 2*self.h-e, lo, hi),
                    b_scale(b)*mode(b, src, state))
        return (combined_a(a, src, state, e, lo, hi),
                b_scale(b)*mode(b, state, dst))

    def entry(self, lo, hi, x, y, u, v, column=False):
        return sum(prod(self.factors(lo, hi, x, y, u, v, state, column))
                   for state in self.indices(lo, hi, column))
