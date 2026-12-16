# Discovering the modulus from the graph

**For KG(3k,k), the triangle test finds a contradiction modulo a prime p
exactly when p divides k.** This is a statement about the test below.
It does not restrict other proofs over the same field. The [novelty
audit](Audit.md) identifies the procedure as an affine relaxation and
gives an explicit separation from NulLA. [Kneser.lean](Kneser.lean)
proves the general criterion and the stronger unit criterion over rings.

The motivating example has 84 vertices, one per triple from nine labels.
Two vertices are adjacent when the triples are disjoint. Can we assign
three colors so that adjacent vertices have different colors?

[modular.py](modular.py) receives an adjacency list. It tries primes in
increasing order, up to a configurable limit of 11 by default. The labels
are used only to generate the graph and display the answer.

| Graph | Vertices | Triangles | First successful prime | Vertices in the witness |
|---|---:|---:|---:|---:|
| KG(6,2) | 15 | 15 | 2 | 3 |
| KG(9,3) | 84 | 280 | 3 | 4 |
| KG(12,4) | 495 | 5,775 | 2 | 5 |
| KG(15,5) | 3,003 | 126,126 | 5 | 6 |

## The four triples the solver found

Number the labels from 0 through 8. For **each** color, the solver
deduced that its count on these four triples must be divisible by three.

    5 6 7       5 6 8       5 7 8       6 7 8

Adding the counts gives four, which is impossible. [Triples.lean](Triples.lean)
checks this particular contradiction from the definition of proper coloring.
It uses the lists of triangles and exclusions from the Python proof.
Lean checks disjointness and derives divisibility by integer arithmetic.
It does not assume that maximum color classes are stars, trust Python's
elimination, or use the Erdős–Ko–Rado theorem.

## What the search knows

Fix a color and give each vertex v an indicator x(v). Every triangle must
use all three colors, so for each triangle abc we have

    x(a) + x(b) + x(c) = t

where t = 1. Keeping t as a coordinate makes the equations homogeneous.
Choose one triangle as an anchor. One of its three vertices must carry the
chosen color. In the branch where that vertex is u, impose x(v) = 0 for
every neighbor v of u. The anchor equation already implies x(u) = t.

For a prime p, solve these three linear systems over the field of p elements.
Allow arbitrary field values, ignoring the remaining Boolean conditions.
This relaxation is safe because every actual color class still satisfies
one of the three systems.

Take the span of their solution spaces. Every proper coloring would put
the sum of its three indicator vectors, including their t coordinates,

    (1, 1, ..., 1, 3)

in that span. If the vector is outside, Gaussian elimination finds a
linear equation that vanishes on all three spaces but fails on this sum.
The code first eliminates shared triangle constraints to work in fewer
coordinates. Testing free coordinates suffices because the sum itself
satisfies every shared equation.

The proof records the equation and three derivations, each a weighted sum
of triangle equations up to the zero neighbor coordinates. The independent
checker replays those sums modulo p. For KG(9,3) the branches use 0, 18 and
9 triangle terms respectively. In the first branch the four witness
vertices are all neighbors of the selected vertex.

## Why it works for every k

Here is a direct proof of the prime criterion, independent of the experiments.
Write x(S) for the value on a k-subset S of the 3k labels. Triangles
are precisely partitions into three k-subsets. Work in any one branch
with chosen anchor vertex U. Only two properties are needed.

1. Every partition has the same sum t.
2. Every k-subset disjoint from U has value zero.

**Swapping two labels has a fixed effect.** For distinct labels a and b,
take any (k−1)-set R avoiding both. Consider the difference

    x(R ∪ {a}) − x(R ∪ {b}).

If another such set S is disjoint from R, compare the partitions beginning
with (R ∪ {a}, S ∪ {b}) and (R ∪ {b}, S ∪ {a}). They have the same third
part. Subtracting their equations gives the same difference for R and S.
For arbitrary R and S, at least k labels remain outside R, S, a and b.
Choose a common disjoint (k−1)-set and compare twice. The difference is
therefore independent of the other labels.

**Only contributions from U survive.** Swapping two labels outside U
has effect zero, since we can measure it on sets wholly outside U.
For each a in U let w(a) be the effect of replacing an outside label by a.
The choice of outside label makes no difference. To obtain any k-set S,
start with its outside labels and enough extra outside labels to reach k,
then swap the extras for the members of S ∩ U. Hence

    x(S) = sum of w(a) over a in S ∩ U.

The weights can be arbitrary field elements. No classification of the
Boolean solutions is required.

**If p divides k**, take any (k+1)-set T. In summing x(S) over the k-subsets
of T, every contributing label occurs exactly k times. The result is zero
modulo p, in every branch. But the all-ones vector gives k+1, which equals
one modulo p. Thus a separating equation exists and the search finds one.

**If p does not divide k**, for every label a take the vector indicating
all k-sets containing a, with t = 1. It satisfies the branch whose anchor
vertex contains a. Summing these 3k explicit vectors gives k at every
vertex and 3k in the last coordinate. Divide by k to obtain the target
vector in the span. No separating equation of this form exists. This
direction uses examples of valid single-color patterns, without claiming
they exhaust the possibilities.

## Scope and reproduction

For a fixed prime the procedure takes polynomial time in the explicit graph
size. There are at most cubically many triangles and only three branches.
It can miss contradictions. In particular, it immediately returns unknown
on triangle-free graphs. [test_modular.py](test_modular.py) includes an
11-vertex triangle-free graph and checks by brute force that no coloring
exists. It also tests scrambled vertex IDs, tampered proofs, other primes,
and all 1,024 labeled graphs on five vertices.

From the repository root, run the following in the Nix shell.

```sh
python3 -B research/sat/modular.py 3 --limit 2
python3 -B research/sat/modular.py
python3 -B research/sat/modular.py 5   # larger optional run
python3 -B -m unittest discover -s research/sat
lean research/sat/Triples.lean
```

The independent project-11 Mathlib cache is needed for the general
theorem. After [setup](../../README.md#reproduce-locally), run `./research/sat/check`
in the Nix shell to verify all Lean files and Python tests. The formal
result concerns linear feasibility. The implementation of elimination
is tested separately in [test_audit.py](test_audit.py).
