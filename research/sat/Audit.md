# What the prime criterion proves

**Verdict.** The criterion is correct. The algorithm is an instance of a
known affine relaxation after a specific choice of constraints. Its prime
dependence describes that relaxation. We found close precedents for the
mathematics, but no source stating the exact pinned Kneser criterion.
Priority for the statement remains unverified. We would describe the work
as an analysis and formalization of an existing method.

## The theorem and its scope

Let k be positive. Choose **any** triangle A, B, C in KG(3k,k), the graph
of k-subsets of 3k labels with edges between disjoint sets. Over a
commutative ring R with identity, the [triangle system](Modular.md) is
feasible **if and only if k is a unit in R**. When feasible, its solution
on graph vertices is unique. In the column belonging to A it is

    x(S) = |S ∩ A| · k⁻¹.

Permute A, B, C for the other two columns. In particular,

| Coefficients | When the linear system rejects |
|---|---|
| Field of characteristic p > 0 | p divides k |
| Rational numbers | Never |
| Integers | k > 1 |
| Integers modulo m, m ≥ 2 | gcd(k,m) > 1 |

These are feasibility claims. Python uses field elimination and only
tries primes up to the configured limit. For example, with the default
limit 11 and k = 13 it would miss the obstruction.

[The Lean proof](Kneser.lean) defines triangles by disjointness and
cardinality and quantifies over all k-subsets of `Fin (3*k)`. It proves
existence of an anchor (`has_anchor`), normalization (`pinned_iff`),
the forced value (`forced_share`), and the criteria (`feasible_iff`,
`modular_iff`, `integer_iff`, `rejects_iff`). The kernel checked the
statements using only propext, Classical.choice and Quot.sound. It does
not verify Python, the history of the result, or the literature comparisons.

### Why the forced value matters

A branch is a linear subspace, or a submodule over a ring. Thus the sum
of its three branch spaces consists of one vector from each. In any
decomposition of the target, evaluate at A. The B and C branches vanish
there, so the A branch equals one at A. Its anchor equation sets its
last coordinate to one as well. The same holds for B and C, even in
characteristic three. No division by three is involved.

The [exchange argument](Modular.md#why-it-works-for-every-k) writes each
column as a sum of label weights supported on its own anchor block. Add
the three weight functions. Every k-subset now has weight one. Exchanging
a single label shows that all weights have the same value d. Consequently
kd = 1. Since the blocks partition the labels, each column has exactly
the claimed form. Conversely those values satisfy all the equations.

This also shows why **feasible does not mean colorable**. For k > 1 take
one label from A, one from B, and the remaining k−2 from C. In every
nonzero ring where k is invertible, two entries in this row are units.
A true coloring would have exactly one nonzero entry. For KG(9,3) over
the binary field the row is (1,1,1). It sums to one and violates the
actual color relation.

## Algorithm identification

### Exact equivalence to a known affine relaxation

[Brakensiek and Guruswami, Relaxation 3.2](https://eccc.weizmann.ac.il/report/2018/059/revision/1/download/#page=15)
replace each local relation of a constraint satisfaction problem by its
affine hull over a chosen ring. Here is the exact instance for **any**
simple graph with an anchor triangle.

1. Use one Boolean indicator per vertex and color. Require exactly one
   color per vertex. On each edge forbid simultaneous use of each color.
2. Add the valid constraint that every triangle uses each color exactly
   once. Fix the three anchor colors by color symmetry. Explicitly forbid
   each fixed color on its anchor vertex's neighbors.
3. Apply the relaxation once, with the Boolean embedding 0,1 into R and
   coefficients in R.

The exactly-one relation consists of the three basis vectors, whose
affine hull is the equation that the coordinates sum to one. The
binary exclusion relation contains (0,0), (1,0), (0,1), whose affine
hull is the entire plane. Unary facts stay fixed. These are precisely
the equations after the normalization above. Conversely every solution
gives a target decomposition. Hence the span calculation and this
application of Relaxation 3.2 make identical decisions. The solver also
extracts a separating equation and three derivations over the field.

The preprocessing is essential. With just binary edge exclusions the
affine hull discards them. Even with triangles, omitting the anchor and
its exclusions lets the unpinned system on this family pass over the
integers. Take two columns equal to a single star indicator f and the
third equal to 1−2f. Each triangle meets that star once.

### Where other consistency algorithms differ

* [Brakensiek, Guruswami, Wrochna and Živný, §2](https://arxiv.org/pdf/1907.04383)
  use signed **integer** local weights for the affine step. On the same
  Boolean factors, projecting those weights to unary marginals gives
  exactly the integer version above. Binary exclusions admit signed
  tuple weights (1−x−y,x,y), while exactly-one tuple weights are the
  marginals themselves. The combined LP plus affine procedure also
  filters support. The prime scan does not implement that step.
* [Jonsson and Thapper, Algorithm 1](https://www.ida.liu.se/~petjo00/Research/Papers/Conference/C55/C55.pdf#page=6)
  repeatedly intersect the current global space with a **relation** and
  take the affine hull. Their setting is semilinear constraints over the
  rationals. On our pinned Boolean formulation over the rationals, the
  first intersection of local hulls already forces the singleton above.
  Revisiting a violated exactly-one relation empties it. The same argument
  works for the analogous iteration over a field. This separates iteration
  from a single relaxation for all k > 1 with k invertible.
* [Lichter and Pago, §§2 and 5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/LIPIcs.ICALP.2025.166/LIPIcs.ICALP.2025.166.pdf)
  distinguish integer affine k-consistency, BLP+AIP, BA and CLAP. Those
  procedures involve larger local assignments, support filtering or
  iteration. Equivalence here is to the specified basic relaxation. It
  does not establish equivalence to a hierarchy level on raw graph input.

## How much of the mathematics was known?

For the point versus k-set incidence matrix W, each branch is exactly
the span of the rows indexed by its anchor block, appending a final one
to each row. One inclusion is the exchange argument. For the reverse
inclusion, a label belongs to exactly one set of every partition and
none of the sets disjoint from its own block. Thus the algorithm
reconstructs a classical incidence space from adjacency alone.

* [Wilson, Theorems 1 and 2 (1990)](https://www.sciencedirect.com/science/article/pii/S0195669813800467/pdf#page=2)
  gives the modular ranks and integral diagonal form of inclusion
  matrices. For t = 1 and v = 3k the diagonal has v−1 ones and one k.
  The rank drops by one exactly at primes dividing k. Rank alone does
  not specify which right-hand side fails. Here the all-ones question
  reduces directly to kd = 1 by the exchange of labels.
* [De Boeck, Storme and Švob, Theorem 2.5](https://arxiv.org/pdf/1601.03628)
  connect constant intersections with uniform partitions to the point
  incidence row space for characteristic vectors of Cameron–Liebler
  classes. The resemblance is close. They study set families, whereas
  our branch vectors can have arbitrary ring values and vanish on a
  specified neighborhood. One cannot simply transfer the unanchored
  row-space claim to modular weights. For p dividing k, the constant
  one function has constant partition sum three but is outside the
  point row space over the field.

The potentially distinctive statement is the precise effect of the
anchor exclusions over arbitrary rings. The rank phenomenon itself is
classical. The proof is elementary given the incidence viewpoint. We
found no basis for claiming a new general algorithm or priority for a
new theorem.

## Nullstellensatz comparison

A Nullstellensatz refutation writes 1 as a sum of polynomial multiples of
input equations. NulLA searches for such an identity by bounding the
multipliers and solving for their coefficients. Keep **multiplier degree**
separate from the maximum **total degree of products**.

### Direct relation for the indicator encoding

For the pinned formulation above, include all linear equations used by
the test, the Boolean equations and the quadratic exclusions. Rejection
over a field is exactly existence of a Nullstellensatz identity of total
product degree at most one in this augmented system. Only constant
multiples of the linear equations can enter. Inconsistent linear systems
give precisely such identities by row reduction.

There is also a bound without the pins. Keep vertex sums, same-color edge
products and triangle sums. For each branch u the certificate expresses
the same linear form L(x,1) as a combination of triangle equations and
neighbor indicators. For a fixed color multiply that expression by
the anchor indicator x(u). The neighbor terms are now edge products.
Sum over the three u and use the anchor triangle equation to obtain
L(x,1) in the ideal. Sum over colors and apply the vertex equations.
The resulting constant L(1,…,1,3) is nonzero, so divide by it.
This gives total product degree at most **two** in this triangle-augmented,
unpinned encoding. This implication does not assert a converse.

For the usual one-hot encoding with vertex sums, Boolean equations,
within-vertex exclusions and edge exclusions, one can also remove the
added triangle equations. Multiply a triangle equation by the product
of the three vertex sums, each equal to one. In the expansion, terms
assigning a repeated color contain an edge product. On the remaining
terms the equation vanishes by idempotence and within-vertex exclusions.
Replacing the product of sums by one costs only the vertex equations,
by telescoping. This derives a triangle equation in total degree at most
four. Its multipliers in the preceding argument have degree at most one,
so the corresponding unaugmented bound is **five**. These upper bounds
are for positive instances of the rejection test, with no minimality claim.

### A different encoding defeats the prime restriction

[De Loera, Lee, Malkin and Margulies, Table 1](https://www.math.ucdavis.edu/~deloera/RECENT_WORK/jsc09_issac08.pdf#page=19)
report a multiplier-degree-one result on KG(8,3). [De Loera, Hillar,
Malkin and Omar, Theorem 2.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v17i1r114/pdf/#page=5)
characterize such binary-field certificates using oriented partial
triangles and chordless four-cycles. Their equations are

    Xᵢ³ + 1 = 0                 for vertices
    Xᵢ² + XᵢXⱼ + Xⱼ² = 0        for edges.

Colors live among the cube roots of unity in an extension of the binary
field. The coefficient field is F₂. In characteristic three the same
root encoding degenerates, since X³−1 = (X−1)³. Do not compare these
degrees directly with degrees for indicators.

[The independent audit](test_audit.py) found an identity on KG(8,3)
using one vertex polynomial and 87 variable-times-edge products. Direct
expansion leaves only 1. KG(8,3) is triangle-free and sits inside KG(9,3).
The identity therefore works on KG(9,3) over F₂ where the triangle test
provably fails. Its multiplier degree is one and total product degree is
three. This disproves both equivalence to this NulLA test and any reading
of the prime criterion as a lower bound on all algebraic proofs.

In fact this single identity transfers to **every KG(3k,k) with k ≥ 2**.
Polynomial identities transfer along a graph homomorphism by substituting
the target variable for each source variable. For a map KG(8,3) → KG(6,2)
use a version of the [Stahl coloring map](https://pure.tue.nl/ws/files/3075886/200911000.pdf#page=63)
up to relabeling. Keep the labels among the first six. If three remain,
drop the largest. If one remains, add the largest available label among
the six. In the latter case a disjoint source triple uses only the first
six and must drop that extra label if it contains it. Thus disjointness
is preserved. The test checks all source edges and replays the projected
identity. For k = 2a + 3b take `a` disjoint copies of this pair map on six-label
blocks and `b` copies of the original triple in nine-label blocks. Their union is a
homomorphism to KG(3k,k). Every k ≥ 2 has such a decomposition.

This special family says little about worst-case degree.
[Lauria and Nordström, Theorem 1.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol079-ccc2017/LIPIcs.CCC.2017.2/LIPIcs.CCC.2017.2.pdf#page=3)
give explicit hard families with linear polynomial-calculus degree for
fixed numbers of colors at least three, including the Boolean indicator
encoding over arbitrary fields. Their roots-of-unity results have field
restrictions. Our calculation does not evade these lower bounds.

## Falsification and reproducibility

Run `nix develop --command ./research/sat/check` from the repository root after
the [project cache setup](../../README.md#reproduce-locally). The general
proof uses the pinned Mathlib via project 11. No arithmetic theorem is
imported. All other SAT Lean files use core Lean.

* A separate dense elimination on three columns checks k = 1, 2, 3 at
  primes 2, 3, 5, including characteristic three and the colorable boundary
  k = 1. Every consistent case has zero free variables. It also compares
  decisions on 60 seeded graphs with an anchor, at each of those primes.
* [Other tests](test_modular.py) cover relabeling, tampered certificates,
  all five-vertex graphs and a triangle-free obstruction.
* **Anchor invariance fails on general graphs.** Join a K₄ and a triangle
  by a two-edge path. Modulo two, anchoring in the K₄ rejects. Anchoring
  on the other triangle permits all three columns to be one on K₄.
  The path's middle vertex can avoid the forbidden anchor color. Thus
  arbitrary vertex ordering can affect a fixed-prime result outside the
  theorem's domain.

The literature search covered general web and scholarly indexes, with
primary papers checked under Kneser coloring, NulLA, degree-one
certificates, polynomial calculus, affine hulls over rings, affine
consistency and AIP, inclusion matrices, and Cameron–Liebler classes.
Neither the searches nor a successful formal proof establish novelty.
The degree conversions and homomorphism argument are written derivations,
not Lean theorems.
