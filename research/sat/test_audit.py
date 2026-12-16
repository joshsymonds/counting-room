"""Independent attempts to falsify the span criterion and stronger claims."""
from itertools import combinations
from math import gcd
from random import Random
import unittest

from modular import _search, graph, kneser, triangles, verify


def inconsistent(adj, anchor, p):
    """Direct, pinned affine relaxation. Independent dense Gauss-Jordan.

    Eliminate with the right hand side as the final column. No nullspaces,
    homogenizing variable, witness extraction or solver helpers.
    """
    n = len(adj)
    width = 3*n
    rows = []

    def equation(indices, rhs):
        row = [0]*width
        for j in indices:
            row[j] = 1
        rows.append(row + [rhs])

    for v in range(n):
        equation(range(3*v, 3*v+3), 1)
    for u, v, w in combinations(range(n), 3):
        if v in adj[u] and w in adj[u] and w in adj[v]:
            for c in range(3):
                equation([3*u+c, 3*v+c, 3*w+c], 1)
    for c, u in enumerate(anchor):
        equation([3*u+c], 1)
        for v in adj[u]:
            equation([3*v+c], 0)
    rank = 0
    for j in range(width):
        pivot = next((r for r in range(rank, len(rows)) if rows[r][j]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        scale = pow(rows[rank][j], -1, p)
        rows[rank] = [x*scale % p for x in rows[rank]]
        for r in range(len(rows)):
            if r != rank and (m := rows[r][j]):
                rows[r] = [(x-m*y) % p for x, y in zip(rows[r], rows[rank])]
        rank += 1
    return any(row[-1] for row in rows[rank:]), width - rank


def nulla_one(adj):
    """Find an identity in F2 with constant vertex and linear edge multipliers.

    By homogeneity, only these multiples can affect degrees 0 and 3.
    Each monomial is a tuple of variable IDs. A bit represents its coefficient.
    """
    monomials = {(): 0}
    multiples = []
    pivots = {}

    def add(term, poly):
        row = 0
        for m in poly:
            row ^= 1 << monomials.setdefault(tuple(sorted(m)), len(monomials))
        combination = 1 << len(multiples)
        multiples.append(term)
        while row:
            j = row.bit_length()-1
            if j == 0:
                return [t for i, t in enumerate(multiples) if combination >> i & 1]
            if j not in pivots:
                pivots[j] = row, combination
                break
            other, history = pivots[j]
            row ^= other
            combination ^= history

    for i in range(len(adj)):
        add((i,), [(), (i,i,i)])
    for i, neighbors in enumerate(adj):
        for j in sorted(neighbors):
            if j > i:
                for k in range(len(adj)):
                    proof = add((i,j,k), [(i,i,k), (i,j,k), (j,j,k)])
                    if proof:
                        return proof


def replay(adj, proof):
    """Expand selected multiples directly by symmetric difference."""
    terms = set()
    for term in proof:
        if len(term) == 1:
            i, = term
            terms ^= {(), (i,i,i)}
        else:
            i, j, k = term
            if j not in adj[i]:
                return False
            for a, b in [(i,i), (i,j), (j,j)]:
                terms ^= {tuple(sorted([a,b,k]))}
    return terms == {()}


class AuditTests(unittest.TestCase):
    def test_nulla_separation(self):
        # KG(8,3) is induced in KG(9,3) by omitting the ninth label.
        labels, adj = kneser(3)
        keep = [i for i, label in enumerate(labels) if 8 not in label]
        sub = graph(len(keep), [(i,j) for i,j in combinations(range(len(keep)), 2)
                                if keep[j] in adj[keep[i]]])
        self.assertEqual(len(sub), 56)
        self.assertFalse(list(triangles(sub)))
        proof = nulla_one(sub)
        self.assertTrue(proof)
        self.assertTrue(replay(sub, proof))
        self.assertEqual((len(proof), sum(len(t) == 1 for t in proof)), (88, 1))
        lifted = [tuple(keep[i] for i in term) for term in proof]
        self.assertTrue(replay(adj, lifted))
        self.assertIsNone(_search(adj, list(triangles(adj)), 2))

        # A homomorphism KG(8,3) -> KG(6,2). This also checks the
        # certificate transfer used for larger disjoint blocks in Audit.md.
        six = set(range(6))

        def shrink(s):
            common = six.intersection(s)
            if len(common) == 3:
                common.remove(max(common))
            if len(common) == 1:
                common.add(max(six - common))
            return tuple(sorted(common))

        pairs, small = kneser(2)
        image = [pairs.index(shrink(labels[i])) for i in keep]
        for i, row in enumerate(sub):
            for j in row:
                self.assertIn(image[j], small[image[i]])
        projected = [tuple(image[i] for i in term) for term in proof]
        self.assertTrue(replay(small, projected))

    def test_direct_system(self):
        for k in (1, 2, 3):
            _, adj = kneser(k)
            ts = list(triangles(adj))
            for p in (2, 3, 5):
                rejected, nullity = inconsistent(adj, ts[0], p)
                self.assertEqual(rejected, gcd(k, p) > 1)
                if not rejected:
                    self.assertEqual(nullity, 0)
                self.assertEqual(bool(_search(adj, ts, p)), rejected)

    def test_other_graphs(self):
        rng = Random(37)
        for _ in range(60):
            n = rng.randrange(3, 11)
            edges = set(combinations(range(3), 2))
            edges.update(e for e in combinations(range(n), 2) if rng.random() < .4)
            adj = graph(n, edges)
            ts = list(triangles(adj))
            rng.shuffle(ts)
            for p in (2, 3, 5):
                decision, _ = inconsistent(adj, ts[0], p)
                h = _search(adj, ts, p)
                self.assertEqual(decision, bool(h))
                if h:
                    self.assertTrue(verify(adj, h))

    def test_anchor_dependence(self):
        # A triangle and K4 linked by a two-edge path. Pinning the K4 exposes it.
        edges = list(combinations(range(4), 2)) + [(3,4), (4,5), (5,6), (5,7), (6,7)]
        adj = graph(8, edges)
        ts = list(triangles(adj))
        self.assertTrue(_search(adj, ts, 2))
        self.assertIsNone(_search(adj, ts[::-1], 2))


if __name__ == "__main__":
    unittest.main()
