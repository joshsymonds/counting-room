# From the spectral plane to the grid bound

## Checked result, 16 December 2026

**Lean checked the grid bounds end to end without an EP hypothesis.**
[Grid.lean](Grid.lean) imports `OAI.LinearAlgebra.SpectralBooks.EveryField`.
Its definition `CountingRoom.Tulsyan.Bridge.prices` applies
[`ofPlane`](Adapter.lean) to the witness and convexity proof from
`OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane K`.
It supplies the resulting `EP Wire A K` to the existing local proofs.
The four exported theorems have no spectral, price, convexity or width
hypotheses. The original interface and proofs remain unchanged.

Write $N=|A|$, $L=\log_2 N$, $X=(4+4\sqrt{2})L$, and $S$ for the sum of
the two network charges. All four statements below quantify over arbitrary
fields, finite nonempty alphabets and finite row and column families. The
decomposition is the exact equality in [Model.lean](../Model.lean). Neither
family has a lower bound on its size. The namespace is
`CountingRoom.Tulsyan.Bridge`.

| Declaration in Grid.lean | Conclusion |
| --- | --- |
| `square` | $\log_2 S\ge X-\sqrt{2X-1}$ |
| `linear` | $\log_2 S\ge9.32552L-9.39226$ |
| `exponent` | $\log_2 S\ge (4+4\sqrt{2}-\varepsilon)L$ when $\varepsilon>0$ and $L\ge\max(1,2(4+4\sqrt{2})/\varepsilon^2)$ |
| `nine` | $N^9\le S$ when $N\ge485200000$ |

These bounds leave the ninth-power question unresolved here for
$2\le N<485200000$. An optional check proves the corresponding four inequalities
for Tulsyan's exact rank objective. No matching network upper bound is proved.

## The original rank objective

[RankBounds.lean](RankBounds.lean) imports both this bridge and
[Grid33TwoCuts.lean](../Grid33TwoCuts.lean). The declarations in
`Grid33.TwoCuts.Checked` use exactly `Grid33.G`, `Srow` and `Scol` from
[Tulsyan's grid](https://github.com/xennygrimmato/math/blob/2eaec2cca5ba6b9456c8713db59f165b78cc72cc/lean/EthFollowup/Barriers/DecorrelatedGrid33.lean).
Group summands by cheaper cut and factor each of the two resulting tensors.
This produces an exact pair of relaxed network families whose total charge
is at most the original sum of minimum ranks. An upper estimate on that
charge is enough to transfer the lower bounds.

Lean defines the real logarithm at zero to be zero. The logarithmic transfer
therefore treats zero charge separately, using `Grid33.rankSum_ge` to show
the rank sum is at least one for a nonempty alphabet. For `nine`, size zero
is trivial, size one follows from the upstream eighth power, and the large
case uses the bridge. None of the four statements takes an EP hypothesis.
The field and alphabet have type `Type`, with decidable equality on the
finite alphabet. The summand index can be in any universe.

## What bridges the two developments

All upstream names in this section are relative to
`OAI.LinearAlgebra.SpectralBooks` in the
[pinned sources](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/SpectralBooks).
The short local names refer to the bridge namespace.

* [EveryField.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean)
  supplies `matrix_spectral_plane (F : Type*) [Field F]`. It produces one
  `SpectralPlacementPrices F (EuclideanSpace ℝ (Fin 2))` with
  `ConvexOn ℝ Set.univ (P.price T)` for every finite raw tensor. It invokes
  `exists_jointly_convex_spectral_plane (nonTreeWireMetric_every_field F)`.
  The latter witness comes from `allFieldBounds`, including the companion
  border circuit argument and transfer across fields of equal characteristic.
  The plane and all the indices used here live in the required universes.
* [ShadowWidth.lean](ShadowWidth.lean) embeds a pair via `loc`, proving
  `distance` and `dot`. The default product metric would give the wrong
  result. In `width_bound` the maxima defining $f(g)$ and $f(-g)$ are
  attained on the finite occupied set. Thus `Shadow` bounds
  $2(f(g)+f(-g))$ by a sum of absolute projections. The upstream definition
  is $W=\sqrt{2\pi}\,\mathbb E f(G)$. Reflection preserves the standard Gaussian.
  By `normalized_integral_abs_inner` each segment contributes **twice**
  its Euclidean length in this normalization. Hence $4W\le 2\sum_k d_k\le8b$.
* [Flat.lean](Flat.lean) applies `flatDiagonalLaw` on the whole plane.
  The other inputs are `SpectralPlacementPrices.diagonal_mono`,
  `intersectingSubmodular`, `diagonal_pair` and
  `diagonal_triangle_le_half_perimeter`. For a finite set of pairs of
  points, apply convexity to one binary diagonal indexed by that set.
  `price_binaryDiagonal_eq` gives the images of the two projections and
  their pointwise convex combination, removing repetitions at each step.
  This proves the needed joint convexity directly. It bypasses the CAT(0)
  chart and geodesic hypotheses of `flatDiagonalLaw_isometry`.
* [Values.lean](Values.lean) turns $T$ into `SiteTensor.Raw` with leg type
  $A$ at every index. `value` is zero at zero and $2^{P.price/2}$ elsewhere.
  `move` specializes `SpectralPlacementPrices.transport` to the same array
  at two lists of points. `pureValue` groups all legs at each of two
  distinguished sites, leaving other legs separate. At each distinguished
  site a map from the unit reads its fiber, filling missing arguments by
  a fixed letter. Locality proves independence of those fillers. All
  remaining maps are constant one. This gives a genuine
  `SiteTensor.Raw.Restricts` proof, including empty fibers. Use
  `SpectralPlacementPrices.group` and `placed_mono` to finish.
* [Wires.lean](Wires.lean) proves `matching_class` using
  `SiteTensor.ofRaw_finProduct` and `SiteTensor.Raw.reindex_equivalent`.
  For each wire group a Boolean-indexed diagonal by $b\mapsto(e,b)$.
  At each leg the product of the fibers has precisely one free letter.
  This proves a tensor-class identity before any geometric collisions.
  Multiplicativity and `Real.logb_prod` now apply since the factors are
  nonzero. `SiteTensor.rawLogPrice_group_diagonal` changes the alphabet
  dimension, and the binary diagonal pair costs exactly its distance.
* [Adapter.lean](Adapter.lean) uses
  `SpectralPlacementPrices.all_zero_or_normalized_at` from
  `SpectralPlacementPrices/ShortenPrice.lean`, also used in the wire proof.
  This rests on `exists_spectralPrice_of_placement`, which factors a list
  through its range and pulls a point back by a **surjective** grouping.
  Thus no unused hubs enter the terminal scale. In the positive-scale branch,
  evaluating the full binary diagonal by `SiteTensor.ofRaw_diagonal_fin_eq_natCast`
  gives spectral value 2, so $c=P.price(\mathrm{diag}_2)=W\le2b$.
  `normalized_value` proves $F(T)^{1/b}=\varphi(T)^{c/(2b)}$ including
  zero. Apply `SiteTensor.ordinary_sum_value_le` on two summands followed by
  `Real.rpow_add_le_add_rpow`. Selecting one large summand instead would
  lose the gain in the local `combine` theorem. When all log prices vanish,
  the nonzero exponential values are one. No division by a zero width occurs.

[Checks.lean](Checks.lean) tests three ways an extension could fail.
`cancellation` proves that bare exponentiation would return one on $T+(-T)$.
`collapsed_value` proves that one is correct on a nonzero tensor at one site.
`noEmptyAlphabet` proves that for nonempty wires and an empty alphabet,
`EP` is uninhabited. There are no assignments, so matching equals zero,
contradicting the positive wire value. The original grid theorem already
has `[Nonempty A]`. The adapter uses `[Nonempty E]`, available for `Wire`.

## Verification record

Both checker modes passed. The integer audit passed all three polygon
certificates. The local Lean build covers the square and the large polygon.
The shorter [Checks.lean](Checks.lean) theorem `fromPlane` deliberately takes
the exact existential conclusion of `matrix_spectral_plane` so the adapter can
be tested without its expensive import. The full proof imports that theorem
itself and uses no such input. The full import introduces a keyword
`matching`, so the wrapper spells out `CountingRoom.Tulsyan.matching`.

Lean's `#check` output for `nine` has the following type, with line breaks
adjusted.

```lean
CountingRoom.Tulsyan.Bridge.nine {A K I J : Type}
  [Fintype A] [Nonempty A] [DecidableEq A] [Field K] [Fintype I] [Fintype J]
  (R : I → Net true A K) (C : J → Net false A K)
  (h : groupT R + groupT C = «matching» Full A K)
  (large : 485200000 ≤ Fintype.card A) :
  Fintype.card A ^ 9 ≤ total R + total C
```

`#print axioms` returned exactly `[propext, Classical.choice, Quot.sound]`
for `matrix_spectral_plane`, `ofPlane`, `prices`, `square`, `linear`,
`exponent` and `nine`. [Consumer.lean](Consumer.lean) separately imports
the compiled grid module and applies `Bridge.nine R C h large` at the
specified type. There are no remaining bridge obligations.

## Reproduction

Use the repository's Lean 4.34.1 shell with project 11's prepared Mathlib at
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The OpenAI checkout must be at
`.reference/openai/math` at `d8a83e95f2784780115951f4e26343f0de305676`.
From the Counting Room root, run either command.

```sh
nix develop --command check-bridge adapter
nix develop --command check-bridge full
```

The first checks 219 OpenAI modules, the integer audit, all five local
grid modules, the adapter, and its application in `fromPlane`.
The second checks [Grid.lean](Grid.lean) and its consumer, including the full `EveryField`
build, bringing the OpenAI module count to 7,241.
It downloads the two archives at the commits pinned in OpenAI's Lake
manifest, verifies SHA-256 and applies the supplied Lean compatibility
patches in temporary storage. It uses 37 Lemmata and 5 FixedPointTheorems
modules. [build.py](build.py) follows the import closure with three
single-threaded Lean processes by default. Set `BRIDGE_JOBS` from 1 to 4
to adjust concurrency. [check](check) uses a private first
`LEAN_PATH` entry followed by the existing project 11 dependency paths,
avoiding Lake writes in either reference tree. Local modules use
`-DwarningAsError=true` and print axiom dependencies.

To include the rank check, pass the pinned Tulsyan Lean directory.

~~~sh
nix develop --command check-bridge full /path/to/math/lean
~~~

[check-rank](check-rank) copies and verifies the SHA-256 hashes of the
three imported Tulsyan sources before compiling them privately with the
same Mathlib. It checks axiom output for each of the four rank theorems.
No Lake build or writes in the upstream directory are required.

The Nix wrapper locks a persistent cache under
`$XDG_CACHE_HOME/counting-room` or `~/.cache/counting-room`. Invoking the
script directly uses temporary storage by default. To isolate a replay,
set a private directory for these exact pins.

```sh
export BRIDGE_BUILD=$(mktemp -d)
nix develop --command ./research/tulsyan/bridge/check full
```

The checker reuses compiled upstream modules and rebuilds the local proofs.
It checks for the additional Lean module files alongside each Lemmata
object. Use a fresh directory for a clean build. The initial run took about
13 hours and 8.3 GiB beyond the prepared Mathlib installation.

## Related work and scope

The [OpenAI scope note](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/379.md)
describes finite-dimensional prices. No infinite-dimensional theorem is
needed. An independent example of using the same upstream existence
declaration is Kominers and Thaler's
[communication complexity formalization](https://github.com/GUJustin/inner-product-ph-lean#checking-the-proofs),
which uses a different revision and a rectangle argument. The grouped
rank and placement background is in the [original audit](../Audit.md).
This investigation concerns formal verification of the existing grid
bounds and makes no priority claim.
