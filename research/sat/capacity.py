"""A polynomial-time partial SAT solver. Input is a sequence of clauses of
signed, nonzero integers. Output is a model, a shortage witness, or None.
"""

from collections import deque
from dataclasses import dataclass
from itertools import combinations


@dataclass(frozen=True)
class Shortage:
    clauses: tuple[int, ...]
    # Each slot holds occurrences (clause number, literal position).
    slots: tuple[tuple[tuple[int, int], ...], ...]


def verify(cnf, proof):
    """Check the contradiction without trusting grouping or matching."""
    ids = set(proof.clauses)
    if not ids <= set(range(len(cnf))) or len(ids) <= len(proof.slots):
        return False
    required = {(i, j) for i in ids for j in range(len(cnf[i]))}
    if required != {pos for slot in proof.slots for pos in slot}:
        return False
    binary = {frozenset(c) for c in cnf if len(c) == 2}
    for slot in proof.slots:
        for (i, j), (k, l) in combinations(slot, 2):
            if frozenset((-cnf[i][j], -cnf[k][l])) not in binary:
                return False
    return True


def evaluate(cnf, true_vars):
    return all(any((abs(x) in true_vars) == (x > 0) for x in c) for c in cnf)


def solve(cnf):
    """Match all positive clauses to slots of mutually exclusive choices."""
    conflicts = set()
    for clause in cnf:
        if any(type(x) is not int or x == 0 for x in clause):
            raise ValueError("Use nonzero signed integer literals")
        if len(clause) == 2 and max(clause) < 0:
            a, b = clause
            conflicts.update([(-a, -b), (-b, -a)])

    # Group occurrences, not variables. A variable can satisfy many clauses.
    # Only slots containing a neighbor can be candidates for a new member.
    slots, edges, by_var = [], {}, {}
    neighbors = {}
    for a, b in conflicts:
        neighbors.setdefault(a, set()).add(b)
    for i, clause in enumerate(cnf):
        if any(x < 0 for x in clause):
            continue
        edges[i] = {}
        for j, x in enumerate(clause):
            candidates = {s for v in neighbors.get(x, ()) for s in by_var.get(v, ())}
            s = next((s for s in sorted(candidates)
                      if all((x, cnf[k][l]) in conflicts for k, l in slots[s])), len(slots))
            if s == len(slots):
                slots.append([])
            slots[s].append((i, j))
            by_var.setdefault(x, set()).add(s)
            edges[i][s] = x

    # Augment one clause at a time. A failed search exposes a set with
    # strictly fewer neighboring slots than clauses (Hall's theorem).
    owner, match = {}, {}
    for root in edges:
        queue, seen, parent = deque([root]), {root}, {}
        while queue:
            i = queue.popleft()
            for s in edges[i]:
                if s in parent:
                    continue
                parent[s] = i
                if s not in owner:
                    while True:
                        k = parent[s]
                        owner[s] = k
                        old = match.get(k)
                        match[k] = s
                        if old is None:
                            break
                        s = old
                    queue.clear()
                    break
                if owner[s] not in seen:
                    queue.append(owner[s])
                    seen.add(owner[s])
        if root not in match:
            witness = tuple(tuple(pos for pos in slots[s] if pos[0] in seen) for s in parent)
            return Shortage(tuple(sorted(seen)), witness)

    model = {edges[i][s] for i, s in match.items()}
    return model if evaluate(cnf, model) else None


def parity_witness(n, tight):
    """Return an odd subset meeting every supplied set evenly, or None.

    Sets are n-bit masks. Reduce the all-ones vector against a binary
    row basis. A nonzero remainder gives a separating linear functional.
    """
    rows = {}
    for mask in tight:
        if not 0 <= mask < 1 << n:
            raise ValueError("Set contains an out-of-range vertex")
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in rows:
                rows[pivot] = mask
                break
            mask ^= rows[pivot]

    target = (1 << n) - 1
    for pivot in sorted(rows, reverse=True):
        if target >> pivot & 1:
            target ^= rows[pivot]
    if not target:
        return None

    # Set one free coordinate, then enforce orthogonality to each basis row.
    witness = target & -target
    for pivot in sorted(rows):
        if (witness & rows[pivot]).bit_count() % 2:
            witness |= 1 << pivot
    return witness


def pigeonholes(choices):
    """Encode a bipartite graph using one variable per edge."""
    cnf, holes = [], {}
    var = 0
    for options in choices:
        row = []
        for hole in options:
            var += 1
            row.append(var)
            holes.setdefault(hole, []).append(var)
        cnf.append(tuple(row))
    for group in holes.values():
        cnf.extend((-a, -b) for a, b in combinations(group, 2))
    return cnf


if __name__ == "__main__":
    for n in (10, 100, 1000):
        for m in (n, n+1):
            cnf = pigeonholes([((i-1) % n, i % n, (i+1) % n) for i in range(m)])
            result = solve(cnf)
            if isinstance(result, Shortage):
                assert verify(cnf, result)
                status = f"UNSAT ({len(result.clauses)} demands, {len(result.slots)} slots)"
            else:
                assert result is not None and evaluate(cnf, result)
                status = "SAT (model checked)"
            print(f"{3*m:5} variables  {len(cnf):5} clauses  {status}")
