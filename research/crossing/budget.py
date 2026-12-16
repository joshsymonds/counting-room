"""Exact, integer-only cost planner for Appendix B. No tensor entries required."""
from itertools import accumulate
from math import sqrt


def bits(n):
    """Index length for a nonempty set of n states."""
    if n < 1:
        raise ValueError("empty index")
    return (n - 1).bit_length()


def counts(width):
    # Euler's pentagonal recurrence. Stop after the last possible energy.
    if width < 1:
        raise ValueError("width must be positive")
    p, h = [1], None
    while h is None or len(p) <= 4*h:
        n = len(p)
        j, sign, total = 1, 1, 0
        while (a := j*(3*j-1)//2) <= n:
            total += sign*p[n-a]
            if a+j <= n:
                total += sign*p[n-a-j]
            j, sign = j+1, -sign
        p.append(total)
        if h is None and total >= 1 << width:
            h = n
    return h, list(accumulate(p, initial=0))


class Plan:
    def __init__(self, width):
        self.width = width
        self.h, self.prefix = counts(width)

    def widths(self, lo, hi):
        """Masks [lo,hi] inclusive, using one shared label per partition."""
        h, sums = self.h, self.prefix
        if not -2*h <= lo <= hi <= 2*h:
            raise ValueError("invalid interval")
        row = sums[2*h+hi+1] - sums[max(0, lo)]
        col = sums[2*h-lo+1] - sums[max(0, -hi)]
        return min(bits(row), 2*self.width), min(bits(col), 2*self.width)

    def cover(self, budget, limit=None):
        """Minimum number of intervals at the stated integer width budget."""
        start, end = -2*self.h, 2*self.h
        groups = []
        while start <= end:
            if limit is not None and len(groups) >= limit:
                return None
            low, high = start-1, end+1
            while low+1 < high:
                mid = (low+high)//2
                if sum(self.widths(start, mid)) <= budget:
                    low = mid
                else:
                    high = mid
            if low < start:
                return None
            groups.append((start, low))
            start = low+1
        return groups

    def optimal(self, limit):
        """Minimize maximum charged width among at most limit intervals."""
        if limit < 1:
            raise ValueError("positive piece limit required")
        low, high = -1, 4*self.width
        while low+1 < high:
            mid = (low+high)//2
            if self.cover(mid, limit) is None:
                low = mid
            else:
                high = mid
        return high, self.cover(high, limit)

    def scheduled(self, depth):
        """Root-relative piece cap from Recurrence.md."""
        if depth < 0:
            raise ValueError("negative depth")
        return self.optimal(min(4*self.h+1, 2 if depth == 0 else 16*depth**2))


def frontier(limit, steps=52):
    """Numerical half-width optimum on the unit quarter-circle, not a proof."""
    if limit < 1:
        raise ValueError("positive piece limit required")
    low, high = sqrt(2.), 2.
    for _ in range(steps):
        budget = (low+high)/2
        q = 0.
        for _ in range(limit):
            q = min(1., (budget - sqrt(1.-q))**2)
            if q >= 1.:
                break
        if q >= 1.:
            high = budget
        else:
            low = budget
    return high/2


def report(width):
    plan = Plan(width)
    raw = 4*plan.h+1
    base, groups = plan.optimal(raw)
    print(f"{width:5} {plan.h:6} {raw:7} {base:6} {len(groups):7} "
          f"{bits(raw):5} {bits(len(groups)):5}  "
          + " ".join(f"{plan.optimal(i)[0]:5}" for i in (2,3,4,8)))


if __name__ == "__main__":
    import sys
    print(" bits      h     raw   peak  merged   tag  tag'      2     3     4     8")
    for width in map(int, sys.argv[1:] or (8, 16, 32, 64, 128, 256)):
        report(width)
    print("Limiting rho by piece cap")
    for count in (1,2,3,4,8,16,32,64):
        print(f"{count:3} {frontier(count):.9f}")
