# Audit of the two-cut argument

[Main proof and reproduction](README.md) · 16 December 2026

## What the Lean theorem assumes

The input `EP` in [Prices.lean](Prices.lean) is a small interface to [OpenAI, Theorem 1.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex) and its [§2 price calculus](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/prices.tex). Here is the mathematical translation. The field is arbitrary. All arrays are finite. Use the plane throughout and restrict the theorem's single compatible assignment to these arrays. Write $F_p(T)=2^{H(T;p)/2}$ for nonzero $T$ and set $F_p(0)=0$. Except on sets of width two, $F_p$ itself need not be a spectral point.

| Field | Justification |
|---|---|
| `nn`, `zero` | Exponentiation and the zero convention. |
| `wires` | An equality of dimension $N$ costs distance times $\log_2 N$. Disjoint indices give a tensor product, even when several factors are at one site. Multiplicativity adds the prices. |
| `pure` | Functions supported at two individual sites give a product vector. Any unused factors are all-ones vectors. This is obtainable from a scalar by local linear maps. |
| `move` | Supply an independent wire of dimension $N$ between old and new locations for each leg. Contract by the identity pairing on the old side. Restriction monotonicity gives §2's transport estimate. Enlarge to the union of both site sets by compatibility. A zero tensor remains zero. |
| `add` | For sites of width $W>0$, $F_p^{2/W}$ is spectral. Ordinary addition is restriction of a direct sum by local addition of blocks. The projected-length certificate below implies $W\le 2b$. Raise the sum bound to $W/(2b)\in(0,1]$ and use subadditivity of that power. At a singleton, a nonzero tensor has price zero and the inequality is immediate. |

For the last row, `Shadow` bounds twice every projected difference by a sum of absolute projected segment lengths, with total Euclidean length at most $4b$. Take the largest difference for each direction and average with the Gaussian normalization in Theorem 1.1. With $W=\sqrt{2\pi}\,\mathbb E h(g)$ for the support function $h$, reflection makes the two support expectations equal. A normalized absolute projection averages to **twice** its segment length. Thus $4W\le 2\sum_k d_k\le8b$, as checked in [ShadowWidth.lean](bridge/ShadowWidth.lean). The Lean lemmas `boxShadow`, `tourShadow` and `EP.segment` prove these pointwise projection tests. They need no convexity assumption on the polygon. One must use width of the terminal support here. Compatibility lets us remove unused hubs before ordinary addition. Keeping arbitrary extra sites in the normalization could weaken the result.

**Verification boundary.** The lightweight check assumes these fields. The [full check](bridge/README.md#reproduction) constructs them in Lean. [Adapter.lean](bridge/Adapter.lean) handles grouping, transport, zero and normalization, and [Grid.lean](bridge/Grid.lean) applies the spectral plane existence theorem over the given field. The additional [rank check](bridge/RankBounds.lean) uses the same plane after translating the cuts. The upstream [scope note](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/379.md) reports finite-dimensional results. Relevant declarations include [matrix_spectral_plane](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/SpectralBooks/EveryField.lean), [flatDiagonalLaw_isometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/SpectralBooks/SpectralFlatLaw.lean), [rawLogPrice_transport](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/SpectralBooks/RawPriceTransport.lean) and [ordinary_sum_value_le](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/LinearAlgebra/SpectralBooks/PriceOrdinary.lean). No infinite-dimensional existence result is needed here.

## Stress tests

* **One coordinate per cell would change the calculation.** At a $++$ cell a diagonal leg can use $(a,a)$, a horizontal leg $(a,c)$ and a vertical leg $(c,a)$. Repeating a site is fine. Identifying the underlying indices would change the target tensor. The full identity must hold before any input tables are plugged in.
* **Combinatorics.** `pairs` bijects nine rectangles with two choices of unordered pairs. Each has both diagonals, parametrized by XOR. `freeze_matching` fixes exactly the two inactive wires. The independent [Python check](audit.py) generates the edges by a different enumeration. Freezing uses evaluation at a symbol, avoiding a sum that could vanish in finite characteristic.
* **Scope of locality.** The formal model permits nodes 1 and 2 to see both of their sides' legs jointly. Each table can see the full bond tuple. `ofLocal` embeds ordinary external locality. A pairwise network uses the projections of that tuple to its incident edges. Expanding the tuple gives exactly the product of its dimensions in summands. Dimensions of parallel bonds multiply. This is why an explicit product count equals $2^{c_t}$. A free global selector, a different grouping per leg, or discounted hyperedges could invalidate the charge.
* **Zeros and cancellation.** There is no division by a field element or log of a field value. Orientations can be empty. Even if a whole group cancels, the inequalities use $F(0)=0$. The target has coefficient 1 on a constant input, so a valid decomposition always has positive total mass.
* **Comparison with flattening barriers.** [Tulsyan §4.4](https://hexagonmath.org/pdf/2611.00149v1#page=12) bounds certificates built from flattening inequalities. We can start from the same two cut ranks, then use a spectral point with Euclidean wire distances to compare their sum at a third placement. It would be incorrect to substitute an average of log flattening ranks. Such an average lacks the required direct-sum law. The suggestion following the conjecture that the three bonds must be used together is unnecessary for an asymptotic gain.
* **Quantifiers.** The result controls $S$, giving $\max c_t\ge\log S-\log J$ for $J$ terms. With unrestricted $J$, one may expand everything into cost-zero products. A bound on the largest term alone needs a count restriction. Neither the SAT runtime nor ETH follows. Tensor powers of $R+C$ contain mixed terms, which need not stay cheap in either single orientation. Thus powering cannot simply remove the finite error.

## Sharpness for the two-cut relaxation

This part is on paper. Let $B(N)$ minimize the sum of the row rank of $R$ and the column rank of $C$ over $G=R+C$, isolating index 0 on each axis. Equivalently, sum the smaller of the two ranks per summand and minimize. Grouping by the cheaper cut gives one direction by rank subadditivity, and taking two summands gives the other. Matrix rank factorization realizes each rank as that many products. In `Net` these fit with dimensions $(r,1,1)$ and the third table constant. Hence the lower proof applies to $B$.

Bundle the eight doubly split wires by diagonal, giving a single crossing of two wires of dimension $N^4$. [OpenAI, Theorem 4.1 at zero shift](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/curvature.tex) gives two summands of respective cut ranks at most $N^{4\sqrt2+o(1)}$. To handle the theorem's dimension sequences, fix any $\eta>0$, take equal rates 1 and $n=\lceil(4+\eta)L\rceil$. Eventually both dimensions exceed $N^4$. Restrict both ends of each to the required alphabet, then let $\eta$ decrease to zero in the limsup. The construction is integral.

Tensor each summand with all ten remaining wires. Exactly four cross its designated cut. The other six are local to one side or the other. The rank multiplier is $N^4$. Thus

$$B(N)=N^{4+4\sqrt2+o(1)}.$$

This gives a limit on improvements using only these two ranks. A function on the merged side can require large additional bonds when separated back into nodes 1 and 2. The sharp exponent for the original network cost is still undetermined.

## The binary alphabet

For $N=2$, even optimizing the positions in the [finite price estimate](README.md#2-a-finite-inequality-for-any-placement) cannot reach 9. Use two hub pairs of length 2. Write $T$ for the total wire length, $M$ for the larger travel total and $W$ for twice the width parameter $b$ in that estimate. Thus $W\ge2$ and the terminal diameter is at most $W$. The quantity we aim to maximize is

$$
(T-M)/2-W/2+1.
$$

The geometric reduction below is on paper. [Plane.lean](Plane.lean) checks the last two scalar inequalities in the proof.

Write the two hub displacements as $2u,2v$ with unit $u,v$ and set
$c=|\langle u,v\rangle|$. Replace $M$ by the average of the two travel
totals, which can only improve the right side. A singly crossing wire
saves at most 1 in $T-M$ by the triangle inequality. For a doubly crossing
wire orient the row displacement as $2u$, so the column displacement is
$\pm 2v$. If the terminal displacement is $dw$ with $w$ unit, the row
travel for the two ends together is at least

$$
\lVert dw-2u\rVert\ge d-2\langle w,u\rangle+
\frac{2(1-\langle w,u\rangle^2)}{d+2}.
$$

Indeed, put $z=d-2\langle w,u\rangle$. The squared norm minus $z^2$
equals $4(1-\langle w,u\rangle^2)$, and the norm plus $z$ is at most
$2(d+2)$. If the latter sum vanishes, the correction term is zero. Apply this also to $\pm v$.
Since $d\le W$ and
$\langle w,u\rangle^2+\langle w,v\rangle^2\le 1+c$
(the largest eigenvalue of $uu^\top+vv^\top$ is $1+c$), the saving
per doubly crossing wire is at most $\lVert u\pm v\rVert-(1-c)/(W+2)$.

Let $a\ge b$ be the two lengths $\lVert u\pm v\rVert$. There are four wires of
each type. At $\lambda=1$ the proposed lower bound is at most

$$
4+2(a+b)-\frac{4(1-c)}{W+2}-\frac W2+1
\le 3+c+2(a+b).
$$

The expression decreases for $W\ge 2$. Now $a^2+b^2=4$ and
$c=(a^2-b^2)/4$. Completing squares gives

$$
6-c-2(a+b)=\tfrac{14}{5}+\tfrac{11}{20}a^2-2a+
\tfrac{21}{20}b^2-2b\ge\tfrac{14}{5}-\tfrac{20}{11}-\tfrac{20}{21}>0.
$$

This leaves open other estimates, including ones using all three bonds.
Tensor powering a small decomposition also needs care. A row term tensored
with a column term need not retain either cheap cut.

## Comparison with Crossing

Both AI-assisted investigations started from [Grid.md](../crossing/Grid.md). They shared intermediate results, including the two-cut idea and the polygon placements. The two routes agree on the asymptotic exponent. They do not establish independent discovery. The earlier proof uses three equidistant hubs, width $3/2$ for unit edges. It yields $6\sqrt2 L-24\sqrt L$ for unrestricted $S$. The present proof trades away two wires to use segments whose width equals their length. Sixteen wires survive, including eight that are useful in only one cut. The earlier $9\sqrt2$ leading coefficient for **maximum cost with few terms** addresses another regime and remains stronger there. The present checks cover the entire lower-bound deduction from the price interface. [Grid.lean](../crossing/Grid.lean) checks scalar consequences of an assumed grid inequality.

## Literature search and priority

The AI agent that investigated the two cuts reported searching the web on 15 December 2026, including results on arXiv, GitHub, Hexagon, Zenodo and Lemmata. Queries combined the title, author, identifier, conjecture number, network rank, correlated grid decompositions, crossing tensor, restricted partition rank, Euclidean prices, Majdoddin and the proposed exponent. It also paginated the [Hexagon works API](https://hexagonmath.org/api/v1/works?limit=100), screening titles and abstracts of 4,606 distinct records by keyword. This was a metadata search with targeted full-text follow-up. It does not cover every paper's body or unindexed notes.

| Source checked | Relevance |
|---|---|
| [Tulsyan v1](https://hexagonmath.org/2611.00149v1), [working notes §§7–8](https://github.com/xennygrimmato/math/blob/2eaec2cca5ba6b9456c8713db59f165b78cc72cc/research/engine2-decorrelated.md), [Lean Grid33](https://github.com/xennygrimmato/math/blob/2eaec2cca5ba6b9456c8713db59f165b78cc72cc/lean/EthFollowup/Barriers/DecorrelatedGrid33.lean) | Baseline, precise cost and open question. The last change that search found to the notes was [the exponent-eight update](https://github.com/xennygrimmato/math/commit/3cc9e4f77083e22a748ae3d7908ee294ad78ca87). It also checked the author's [later barrier survey](https://github.com/xennygrimmato/math/blob/2eaec2cca5ba6b9456c8713db59f165b78cc72cc/research/sat3/prior-barriers.md) and [clique notes](https://github.com/xennygrimmato/math/blob/2eaec2cca5ba6b9456c8713db59f165b78cc72cc/research/sat3/q2-notes.md). |
| [Majdoddin §4.8](https://arxiv.org/pdf/2610.41622), [Anthropic's two-hub lemma](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/vp-vnp/Paper/Crossing.lean) | Product recursion barriers and an explicit spectral estimate for factorizations on a cut. The hub method has precedent. |
| [OpenAI §6, sharp crossing](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/hilbert.tex), [Khoruzhii](https://lemmata.iol.berlin/crossing-decomposition) | The orthogonal construction for two independent wires and the crossing upper bound are prior work. |
| [Sra, Theorem 3.2](https://hexagonmath.org/pdf/2611.01066v1), [Peng](https://hexagonmath.org/2611.01470v1) | Sra already obtains finite weighted bounds and the gain from counting grouped ranks jointly. His transversal cuts split every pair. The single-cut wires here prevent a direct application. Peng treats restricted partitions and quotes the sharp four-variable exponent. |
| [Liu](https://hexagonmath.org/2611.00994v2), [Tomar](https://hexagonmath.org/2612.00226v5) | Related work on planar prices for ordered circuits and asymptotic graph tensor ranks. These objectives differ from summing charges over a choice of two cuts. |

**Priority assessment.** The search found no external source stating this grid exponent, the matching two-cut asymptotic or these finite certificates. They appear to be candidate extensions of known results. The individual-endpoint idea already occurs in this repository and the general spectral machinery is prior work. Search coverage, priority and the translation of the theorem into Lean assumptions merit independent review.
