from itertools import combinations, product
import unittest

from capacity import Shortage, evaluate, parity_witness, pigeonholes, solve, verify


def coloring(n, edges):
    rows = [tuple(3*i+j for j in (1, 2, 3)) for i in range(n)]
    return rows + [(-x, -y) for a, b in edges for x, y in zip(rows[a], rows[b])]


def wheel():
    """Three-color a pentagon with a central vertex adjacent to every rim vertex."""
    edges = [(i, (i+1) % 5) for i in range(5)] + [(5, i) for i in range(5)]
    return coloring(6, edges), edges


class CapacityTests(unittest.TestCase):
    def test_all_graphs_up_to_four_by_three(self):
        for n in range(1, 5):
            for masks in product(range(8), repeat=n):
                choices = [[j for j in range(3) if mask >> j & 1] for mask in masks]
                cnf = pigeonholes(choices)
                possible = any(len(set(xs)) == n for xs in product(*choices))
                result = solve(cnf)
                if possible:
                    self.assertIsInstance(result, set)
                    self.assertTrue(evaluate(cnf, result))
                else:
                    self.assertIsInstance(result, Shortage)
                    self.assertTrue(verify(cnf, result))

    def test_all_two_variable_formulas(self):
        clauses = [(x,) for x in (-2, -1, 1, 2)] + list(product((-1, 1), (-2, 2)))
        for mask in range(256):
            cnf = [c for i, c in enumerate(clauses) if mask >> i & 1]
            result = solve(cnf)
            if isinstance(result, Shortage):
                self.assertTrue(verify(cnf, result))
                self.assertFalse(any(evaluate(cnf, m) for m in (set(), {1}, {2}, {1, 2})))
            elif result is not None:
                self.assertTrue(evaluate(cnf, result))

    def test_reuse_and_bad_witness(self):
        cnf = [(1,), (1,)]
        self.assertEqual(solve(cnf), {1})
        self.assertFalse(verify(cnf, Shortage((0, 1), (((0, 0), (1, 0)),))))
        self.assertFalse(verify(cnf, Shortage((0, 1), (((0, 0),),))))

    def test_hidden_shortage(self):
        # More total holes than pigeons, but the first three share only two.
        cnf = pigeonholes([[1, 2]] * 3 + [[3, 4, 5]])
        result = solve(cnf)
        self.assertTrue(verify(cnf, result))
        self.assertEqual(result.clauses, (0, 1, 2))

    def test_wheel(self):
        cnf, edges = wheel()
        self.assertIsNone(solve(cnf))
        # No clique of size four. Every group has at most three occurrences.
        self.assertFalse(any(all((a,b) in edges or (b,a) in edges
                                 for a,b in combinations(group, 2))
                             for group in combinations(range(6), 4)))
        # Check a hand-chosen weighted certificate. Enumerate just the
        # 64 possible vertex sets for ONE color, not all joint assignments.
        weights = [1, 1, 1, 1, 1, 2]
        capacity = max(sum(w * bit for w, bit in zip(weights, bits))
                       for bits in product((0,1), repeat=6)
                       if all(not (bits[a] and bits[b]) for a,b in edges))
        self.assertEqual(capacity, 2)
        self.assertGreater(sum(weights), 3 * capacity)

    def test_tight_capacity_needs_parity(self):
        # Kneser graph KG(6,2). Adjacent vertices represent disjoint pairs.
        pairs = list(combinations(range(6), 2))
        edges = [(i, j) for i, j in combinations(range(15), 2)
                 if set(pairs[i]).isdisjoint(pairs[j])]
        self.assertIsNone(solve(coloring(15, edges)))

        # Exhaust the possibilities for ONE color. All three must cover
        # five vertices each, without overlap, in any solution.
        independent = [mask for mask in range(1 << 15)
                       if all(not (mask >> i & mask >> j & 1) for i, j in edges)]
        self.assertEqual(max(map(int.bit_count, independent)), 5)
        tight = {s for s in independent if s.bit_count() == 5}
        self.assertEqual(len(tight), 6)
        # Each vertex lies in two tight sets. Averaging over all six
        # rules out any strict shortage for any nonnegative weights.
        for i in range(15):
            self.assertEqual(sum(s >> i & 1 for s in tight), 2)

        # Find a set of odd size intersecting each tight set evenly.
        witness = parity_witness(15, tight)
        self.assertIsNotNone(witness)
        self.assertEqual(witness.bit_count() % 2, 1)
        self.assertTrue(all((witness & s).bit_count() % 2 == 0 for s in tight))

    def test_parity_against_exhaustive_search(self):
        for family in range(256):
            sets = [s for s in range(8) if family >> s & 1]
            answers = [m for m in range(8) if m.bit_count() % 2
                       and all((s & m).bit_count() % 2 == 0 for s in sets)]
            self.assertIn(parity_witness(3, sets), answers or [None])


if __name__ == "__main__":
    unittest.main()
