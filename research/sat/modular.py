"""Look for a common modular constraint on the three color classes of a graph.

Only the fixture generator knows what the vertices of a Kneser graph mean.
The solver and the certificate checker use integer vertex IDs and adjacency.
"""
from dataclasses import dataclass
from itertools import combinations
from math import isqrt


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        if a == b or not (0 <= a < n and 0 <= b < n):
            raise ValueError("expected a simple graph on 0,...,n-1")
        adj[a].add(b)
        adj[b].add(a)
    return tuple(map(frozenset, adj))


def kneser(k):
    labels = list(combinations(range(3*k), k))
    masks = [sum(1 << i for i in label) for label in labels]
    edges = ((i, j) for i, a in enumerate(masks) for j in range(i)
             if not (a & masks[j]))
    return labels, graph(len(labels), edges)


def triangles(adj):
    for i, neighbors in enumerate(adj):
        for j in sorted(neighbors):
            if i < j:
                for k in sorted(neighbors & adj[j]):
                    if j < k:
                        yield i, j, k


def _add(row, scale, other, p):
    for i, a in other.items():
        value = (row.get(i, 0) + scale*a) % p
        if value:
            row[i] = value
        else:
            row.pop(i, None)


def _reduce(row, basis, p):
    """Return a residual and the coefficients of the normalized pivot rows."""
    row = row.copy()
    used = {}
    while row:
        i = min(row)
        if i not in basis:
            break
        used[i] = row[i]
        _add(row, -row[i], basis[i], p)
    return row, used


def _basis(rows, p, origins=None, selected=None):
    """Optionally record each pivot as a combination of the input rows."""
    basis = {}
    for index, row in enumerate(rows):
        residual, used = _reduce(row, basis, p)
        if not residual:
            continue
        i = min(residual)
        scale = pow(residual[i], -1, p)
        basis[i] = {j: scale*a % p for j, a in residual.items()}
        if selected is not None:
            selected.append(index)
        if origins is not None:
            origins[i] = {index: scale}
            for j, a in used.items():
                _add(origins[i], -scale*a, origins[j], p)
    return basis


def _kernel(basis, size, p):
    pivots = sorted(basis, reverse=True)
    for free in range(size):
        if free in basis:
            continue
        x = {free: 1}
        for i in pivots:
            value = -sum(x.get(j, 0)*a for j, a in basis[i].items()) % p
            if value:
                x[i] = value
        yield x


@dataclass(frozen=True)
class Proof:
    modulus: int
    anchor: tuple[int, int, int]
    weights: dict[int, int]
    # For each possible vertex of the anchor triangle in this color,
    # list coefficients of triangle equations. Neighbor terms are implicit.
    branches: tuple[dict[tuple[int, int, int], int], ...]


def verify(adj, proof):
    """Check a proof by adding triangle equations. No elimination needed."""
    p = proof.modulus
    n = len(adj)

    def triangle(t):
        return (len(t) == 3 and len(set(t)) == 3
                and all(type(i) is int and 0 <= i < n for i in t)
                and all(j in adj[i] for i, j in combinations(t, 2)))

    if (type(p) is not int or p < 2 or not triangle(proof.anchor)
            or len(proof.branches) != 3
            or any(type(i) is not int or not 0 <= i <= n
                   or type(a) is not int for i, a in proof.weights.items())):
        return False
    # Index n is the homogenizing coordinate t, equal to 1 per class.
    if sum((3 if i == n else 1)*a for i, a in proof.weights.items()) % p == 0:
        return False
    for vertex, terms in zip(proof.anchor, proof.branches):
        totals = [0] * (n+1)
        for triple, coefficient in terms.items():
            if type(coefficient) is not int or not triangle(triple):
                return False
            for i in triple:
                totals[i] += coefficient
            totals[n] -= coefficient
        for i, total in enumerate(totals):
            if i not in adj[vertex] and (total - proof.weights.get(i, 0)) % p:
                return False
    return True


def _explain(adj, anchor, triples, weights, p):
    # Drop coordinates forced to zero. Reconstruct a short derivation in
    # each branch using only original triangles, without trusting the search.
    n = len(adj)
    branches = []
    for v in anchor:
        rows = ({n: p-1, **{i: 1 for i in t if i not in adj[v]}} for t in triples)
        origins = {}
        basis = _basis(rows, p, origins)
        target = {i: a for i, a in weights.items() if i not in adj[v]}
        residual, used = _reduce(target, basis, p)
        if residual:
            raise ArithmeticError("failed to reconstruct witness")
        terms = {}
        for i, a in used.items():
            _add(terms, a, origins[i], p)
        branches.append({triples[i]: a for i, a in terms.items()})
    return Proof(p, anchor, weights, tuple(branches))


def _search(adj, triples, p):
    n = len(adj)
    anchor = triples[0]
    # For one color, every triangle gives x_i + x_j + x_k = t.
    # Parameterize all solutions by their free coordinates.
    rows = ({i: 1, j: 1, k: 1, n: p-1} for i, j, k in triples)
    # Dependent equations stay redundant when coordinates are set to
    # zero. Keep just an independent subset for reconstructing the proof.
    selected = []
    base = _basis(rows, p, selected=selected)
    free = [i for i in range(n+1) if i not in base]
    forms = [{} for _ in range(n+1)]
    for j, vector in enumerate(_kernel(base, n+1, p)):
        for i, a in vector.items():
            forms[i][j] = a

    # The anchor must contain this color at one of its three vertices.
    # Each case zeroes that vertex's neighbors. Span all three subspaces.
    def directions():
        for v in anchor:
            fixed = _basis((forms[j] for j in sorted(adj[v])), p)
            yield from _kernel(fixed, len(free), p)

    combined = _basis(directions(), p)
    # A common equation contradicts a partition iff it is nonzero on
    # (1,...,1,3), the sum of the three putative color vectors.
    for relation in _kernel(combined, len(free), p):
        weights = {free[j]: a for j, a in relation.items()}
        if sum((3 if i == n else 1)*a for i, a in weights.items()) % p:
            return _explain(adj, anchor, [triples[i] for i in selected], weights, p)
    return None


def search(adj, limit=11):
    """Try primes in order, returning a proof or None (unknown)."""
    triples = list(triangles(adj))
    if not triples:
        return None
    for p in range(2, limit+1):
        if all(p % d for d in range(2, isqrt(p)+1)):
            proof = _search(adj, triples, p)
            if proof is not None:
                return proof
    return None


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("sizes", type=int, nargs="*", default=[2, 3, 4],
                        help="values of k for KG(3k,k)")
    parser.add_argument("--limit", type=int, default=11, help="largest prime to try")
    args = parser.parse_args()
    for k in args.sizes:
        if k < 1:
            parser.error("expected k >= 1")
        labels, adj = kneser(k)
        proof = search(adj, args.limit)
        if proof is None:
            print(f"KG({3*k},{k})  unknown through {args.limit}")
            continue
        if not verify(adj, proof):
            raise ArithmeticError("verification failed")
        print(f"KG({3*k},{k})  vertices={len(adj)}  triangles={sum(1 for _ in triangles(adj))}"
              f"  first prime={proof.modulus}  terms per branch={list(map(len, proof.branches))}")
        print("  weights", [(labels[i] if i < len(labels) else "t", a)
                             for i, a in sorted(proof.weights.items())])
