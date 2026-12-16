from dataclasses import replace
from itertools import combinations, product
from random import Random
import unittest

from modular import _search, graph, kneser, search, triangles, verify


class ModularTests(unittest.TestCase):
    def test_prime_switch(self):
        for k in (2, 3, 4):
            labels, adj = kneser(k)
            triples = list(triangles(adj))
            for p in (2, 3, 5):
                with self.subTest(k=k, p=p):
                    proof = _search(adj, triples, p)
                    self.assertEqual(proof is not None, k % p == 0)
                    if proof:
                        self.assertTrue(verify(adj, proof))
                        support = set().union(*(labels[i] for i in proof.weights))
                        self.assertEqual(len(support), k+1)
                        self.assertEqual(len(proof.weights), k+1)

    def test_scrambled_vertices(self):
        _, adj = kneser(3)
        rng = Random(304)
        permutation = list(range(len(adj)))
        for _ in range(10):
            rng.shuffle(permutation)
            scrambled = graph(len(adj), ((permutation[i], permutation[j])
                                         for i, row in enumerate(adj) for j in row if i < j))
            self.assertIsNone(search(scrambled, limit=2))
            proof = search(scrambled)
            self.assertEqual(proof.modulus, 3)
            self.assertTrue(verify(scrambled, proof))

    def test_reject_tampering(self):
        _, adj = kneser(3)
        proof = search(adj)
        self.assertTrue(verify(adj, proof))
        for bad in [replace(proof, weights={}),
                    replace(proof, branches=proof.branches[:-1]),
                    replace(proof, branches=({}, {}, {})),
                    replace(proof, anchor=(0, 0, 0)),
                    replace(proof, modulus=2),
                    replace(proof, weights={len(adj)+1: 1})]:
            self.assertFalse(verify(adj, bad))

    def test_small_graphs_against_brute_force(self):
        edges = list(combinations(range(5), 2))
        found = 0
        for mask in range(1 << len(edges)):
            subgraph = [e for i, e in enumerate(edges) if mask >> i & 1]
            adj = graph(5, subgraph)
            proof = search(adj, limit=3)
            if proof is None:
                continue
            self.assertTrue(verify(adj, proof))
            found += 1
            self.assertFalse(any(all(f[i] != f[j] for i, j in subgraph)
                                 for f in product(range(3), repeat=5)))
        self.assertGreater(found, 0)

    def test_triangle_free_unknown(self):
        # Mycielski construction on a five-cycle. The search has no anchor.
        edges = [(i, (i+1) % 5) for i in range(5)]
        edges += [(5+i, (i+d) % 5) for i in range(5) for d in (-1, 1)]
        edges += [(10, 5+i) for i in range(5)]
        adj = graph(11, edges)
        self.assertEqual(list(triangles(adj)), [])
        self.assertIsNone(search(adj))
        self.assertFalse(any(all(f[i] != f[j] for i, j in edges)
                             for f in product(range(3), repeat=11)))


if __name__ == "__main__":
    unittest.main()
