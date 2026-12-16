"""Exact coordinate checks in the standard basis, before square-root scaling."""
import unittest
from itertools import combinations, product


class Grid(unittest.TestCase):
    def test_legs(self):
        for g in range(2, 9):
            legs = []
            for (i,k),(j,l) in product(combinations(range(g),2),repeat=2):
                for a,b in ((j,l),(l,j)):
                    for r,c,s,d in ((i,a,k,b),(k,b,i,a)):
                        v = [0]*(2*g)
                        v[r], v[s], v[g+c], v[g+d] = 1,-1,1,-1
                        legs.append(((r,c),(s,d),tuple(v)))
            directed = {(x,y):v for x,y,v in legs}
            self.assertEqual(len(legs), g*g*(g-1)**2)
            self.assertEqual(len(directed), len(legs))
            for (r,c),y,v in legs:
                self.assertEqual(sum(t*t for t in v),4)
                self.assertEqual((v[r],v[g+c]), (1,1))
                self.assertEqual(tuple(-t for t in v), directed[y,(r,c)])
