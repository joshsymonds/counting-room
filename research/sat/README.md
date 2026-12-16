# Can we combine counting with arithmetic to decide SAT?

See also [a ring with an exponential solution cover](rings/README.md). This example separates finding a witness from representing every witness with binary clauses.

A deterministic polynomial-time algorithm for every 3-SAT instance would
prove P = NP, by [NP-completeness of 3-SAT](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf).
The [modular experiment](Modular.md) derives a contradiction from
graph edges without listing maximum color classes. It explains why parity
succeeds on pairs and fails on triples, and why arithmetic modulo three
works on triples.

[The audit](Audit.md) compares the method with affine consistency and
Nullstellensatz certificates. [Kneser.lean](Kneser.lean) verifies the
criterion for every positive block size and every prime.

## A puzzle with 15 vertices

Write down the 15 pairs from six labels. Give each pair one of three colors.
Disjoint pairs must have different colors. This is the Kneser graph KG(6,2).
Its SAT encoding uses one positive triple per vertex and a negative binary
clause for each edge and color. Allowing several colors at a vertex is harmless
since we can always keep just one.

A single color forms a pairwise intersecting family. It can have at most
five pairs. To see why, pick two pairs AB and AC of this color. Either
every pair contains A, or BC also appears, leaving only the triangle
AB, AC, BC. The only families of size five are the six stars, one per label.

**Weights alone cannot prove a shortage.** Give the vertices arbitrary
nonnegative weights of total W. Each vertex occurs in two stars, so some
star has weight at least 2W/6. Three times the maximum weight of a single
color can never be strictly below W. This is the familiar limitation of
[fractional coloring](https://pagesperso.g-scop.grenoble-inp.fr/~stehlikm/teaching/gds/lect3.pdf).

**Equality gives us more information.** With uniform weights, 15 vertices
and three colors force all three classes to have size five, with no overlap.
Each must be a star. Look only at AB, AC, BC. Each star covers zero or two
of those pairs. The total must be three. Impossible.

The test in [test_capacity.py](test_capacity.py) enumerates all 32,768 subsets
for a single color, finds the six maxima, and uses Gaussian elimination to find
an odd subset meeting them all evenly. Enumerating the maxima is exponential.
Given their list, `parity_witness` takes polynomial time in the list size
and vertex count. The tests compare it with exhaustive search on all 256
families of subsets of three vertices.

### The same certificate for every KG(3r,r), r ≥ 2

Use all r-subsets of 3r labels, again joining disjoint sets. Let N be the
number of vertices. Every vertex occurs in r of the 3r stars, so the same
averaging argument defeats every strict weighted shortage. By the
[Erdős–Ko–Rado theorem with its equality case](https://www.ibs.re.kr/ecopro/wp-content/uploads/2022/03/topic-comb-lecture10.pdf),
a color has at most N/3 vertices, and equality forces a star since 3r > 2r.
A three-coloring would partition the vertices into three stars.

Pick any r+1 labels. They contain r+1 vertices. A star meets this collection
in either zero or r vertices. Hence r divides r+1, a contradiction.
Equivalently, reduce modulo any prime dividing r. This is a short proof for
a known family, conditional on a structural theorem. It does not require
the full chromatic number of Kneser graphs. This particular argument uses an external
theorem. The separate general Lean proof uses only triangle equations,
anchor exclusions and elementary algebra.

## A partial solver with checkable answers

[capacity.py](capacity.py) treats a positive clause as a demand for one
true literal. It greedily groups occurrences into slots. Every pair in a
slot must be explicitly incompatible by a negative binary clause. A model
would assign a distinct slot to each demand. A failed augmenting path
returns a group of demands whose options fit into too few slots.
The verifier checks the shortage and the exclusions independently.

A successful matching gives a candidate assignment. The solver checks it
against *all* input clauses, returning `None` (unknown) if it fails. Repeated
occurrences of a variable can satisfy several demands. They must not be
automatically collapsed into one slot.

This is polynomial and exact on the bipartite matching encoding in
`pigeonholes`. Each edge has its own variable and the conflict graph is a
disjoint union of cliques, one per nonempty hole. The greedy grouping
recovers those cliques in any order. The tests cover all 4,680 labeled
graphs with one through four left vertices and three right vertices, as
well as all 256 subsets of the eight non-tautological unary and binary
clauses on two variables without repeated literals.

**A limit of matching.** For graph three-coloring with no four-clique,
every slot has at most three occurrences. Any k demands have 3k occurrences
and thus at least k neighboring slots. No such grouping can show a shortage.
An example is a five-cycle with a hub joined to all five vertices.
Give the hub weight two and each rim vertex weight one. A single color
can cover weight at most two, but the total weight is seven. The test checks
this hand-picked certificate by enumeration. The solver does not find weights.

## What happens to low-degree algebraic proofs?

Replace each clause with truth values x, y, z by three fresh bits u, v, w
satisfying odd parity and the implications u → x, v → y, w → z.
[Clause.lean](Clause.lean) checks this equivalence and shows that no
conjunction of quadratic equations over F₂ in just x, y, z has the same
seven solutions.

[Certificates.lean](Certificates.lean) treats Boolean polynomials as functions.
Each input polynomial must vanish. A refutation expresses the constant 1
as a sum of products of input polynomials with literals. Charge an input
its syntactic degree and each additional literal one, taking the maximum
at addition. Cancellation does not refund the budget. This is a static
Boolean Nullstellensatz certificate. Lean checks soundness and both
translations for arbitrary formulas.

| Given a certificate of budget d | Budget after translation |
| --- | --- |
| Split to original | at most 2d |
| Original to split | at most d+1 |

For the first row, set u = x, v = (1+x)y, w = (1+x)(1+y) in F₂.
Parity holds identically. Only the last implication can fail, exactly
when the clause fails. Each auxiliary literal costs at most two factors.
For the other direction let a, b, c be the three false-literal indicators.
Then abc equals the sum of abc(1+u+v+w), bc(au), ac(bv), ab(cw).
That raises the clause budget from three to four.

For fixed degree the certificate search is linear algebra in polynomially
many monomials. But [Alekhnovich and Razborov, Corollary 4.7](https://people.cs.uchicago.edu/~razborov/files/misha.pdf#page=22)
gives linear polynomial-calculus degree lower bounds for random 3-CNF at
fixed sufficiently large density, including characteristic two. At density
10, for example, the expected number of assignments is at most
`2^n (7/8)^(10n)`, which tends to zero. Our direct certificates give
polynomial-calculus derivations within their budget by multiplying out
the literal factors and adding, reducing squares by Boolean axioms.
Thus no fixed budget suffices after this split either. The lower bound
and this comparison to the literature are external to the Lean proofs.
This leaves other algorithms open.

## Reproduce from the repository root

For the complete check, use `nix develop --command ./research/sat/check` after
[fetching the Mathlib cache](../../README.md#reproduce-locally).
The general theorem reuses project 11's pinned Mathlib. The following
commands also work without downloading the arithmetic corpus.

```sh
nix develop
lean research/sat/Clause.lean
lean research/sat/Certificates.lean
lean research/sat/Triples.lean
python3 -B -m unittest discover -s research/sat
python3 -B research/sat/modular.py
python3 -B research/sat/capacity.py
```

These experiments are independent of the downloaded arithmetic proofs.
The [triangle test](Modular.md) answers the question about extracting
congruences for this family. Finding comparable constraints on less
structured instances remains open in this project.
