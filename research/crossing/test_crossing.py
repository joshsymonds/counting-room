from itertools import product
from math import comb, sqrt
from random import Random
import unittest

from budget import Plan, bits, frontier
from identity import Graded, alternating, eight_pieces, psi, row


def target(x, y, u, v):
    return int(x == v and y == u)


class Checks(unittest.TestCase):
    def test_eight(self):
        for x,y,u,v in product(range(8), repeat=4):
            r = sum(psi(k,x,y)*psi(k,v,u) for k in range(8))
            self.assertEqual(r, row(x,y,u,v))
            self.assertEqual(r+row(x,u,y,v), 2*target(x,y,u,v))
        # With column indices (v,y), R is 2I-HHᵀ. The only nonzero
        # eigenvalue of HHᵀ is 8, and hence this flattening is invertible.
        for k,l in product(range(8), repeat=2):
            self.assertEqual(sum(psi(k,x,u)*psi(l,x,u)
                                 for x,u in product(range(8),repeat=2)),
                             8*int(k == l))

    def test_padding(self):
        rng = Random(79)
        for n in range(1,50):
            for _ in range(20):
                x,y,u,v = (rng.randrange(1<<n) for _ in range(4))
                for z in ((x,y,u,v), (x,y,u,x^y^u), (x,y,y,x)):
                    t = (n+2)//3
                    a = eight_pieces(n,*z)
                    self.assertEqual(len(a), t+1)
                    self.assertEqual(sum(a), 2**t*target(*z))
                    self.assertLessEqual(sum(map(abs,a)), 2**t)

    def test_binomial(self):
        for n in range(1,25):
            for i,j in product(range(-2, n+3), repeat=2):
                self.assertEqual(alternating(n,i,j),
                                 sum((-1)**k*comb(n,k)
                                     for k in range(max(0,i), min(j,n)+1)))

    def check_intervals(self, n, examples, intervals):
        g = Graded(n)
        plan = Plan(n)
        for lo,hi in intervals:
            self.assertEqual(plan.widths(lo,hi),
                             tuple(min(2*n, bits(len(list(g.indices(lo,hi,col)))))
                                   for col in (False,True)))
        shifts = range(-2*g.h, 2*g.h+1)
        for z in examples:
            single = {s:g.entry(s,s,*z) for s in shifts}
            self.assertEqual(sum(single.values()), g.scale*target(*z))
            for s in shifts:
                self.assertEqual(single[s], g.entry(s,s,*z,column=True))
            for lo,hi in intervals:
                expected = sum(single[s] for s in range(lo,hi+1))
                for col in (True,False):
                    self.assertEqual(g.entry(lo,hi,*z,column=col), expected)

    def test_small(self):
        self.check_intervals(1, product(range(2), repeat=4),
                             [(i,j) for i in range(-4,5) for j in range(i,5)])

    def test_larger(self):
        rng = Random(883)
        inputs = [tuple(rng.randrange(4) for _ in range(4)) for _ in range(12)]
        inputs.extend((x,y,y,x) for x,y in product(range(4),repeat=2))
        self.check_intervals(2, inputs, [(-8,8), (-8,-4), (-3,3), (4,8), (-2,6)])

    def test_discrete_minimax(self):
        for n in (1, 4, 9, 16):
            p = Plan(n)
            start, end = -2*p.h, 2*p.h+1
            dp = {start:0}
            for m in range(1,8):
                dp = {start:0, **{j:min(max(dp[i],sum(p.widths(i,j-1)))
                                        for i in dp if i<j) for j in range(start+1,end+1)}}
                best, groups = p.optimal(m)
                self.assertEqual(best, dp[end])
                self.assertLessEqual(len(groups), m)
                self.assertEqual([s for i,j in groups for s in range(i,j+1)],
                                 list(range(start,end)))

    def test_rate(self):
        for j, expected in enumerate((1., (1+1/sqrt(2))/2, .8), 1):
            self.assertAlmostEqual(frontier(j), expected)
        plan = Plan(256)
        best, groups = plan.optimal(4*plan.h+1)
        self.assertEqual((plan.h,best,len(groups)),(5371,749,58))
        self.assertEqual(max(sum(plan.widths(s,s)) for s in range(-10742,10743)),best)
        self.assertEqual(plan.scheduled(0), plan.optimal(2))
        self.assertEqual(plan.scheduled(1), plan.optimal(16))
        self.assertEqual(plan.scheduled(2), (best, groups))


if __name__ == '__main__':
    unittest.main()
