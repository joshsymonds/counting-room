# Two cuts of the 3×3 grid

[Vaibhav Tulsyan, Conjecture 4.15](https://hexagonmath.org/pdf/2611.00149v1#page=12) asks for $S=\sum_t 2^{c_t}\ge N^9$ over every field and for **every** alphabet size. Theorem 4.11 gives $N^8$. The [Lean bridge](bridge/README.md) uses the formal proof of the [Euclidean price theorem, Theorem 1.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf) (EP). Put $L=\log_2 N$ and $A=4+4\sqrt2$.

**Lower bounds.** For every field, exact decomposition and $N\ge 2$, take the largest applicable bound below. Each row bounds $\log_2 S$ from below.

| Bound | Evidence |
|---|---|
| $8L$ | Tulsyan's Theorem 4.11 |
| $AL-\sqrt{2AL-1}$ | Square placement, checked in Lean through the bridge |
| $9.32552L-9.39226$ | Large polygon, checked in Lean through the bridge |
| $9.32616L-9.4120445$ | Original PR polygon, integer check in Python and [Lean](Grid33TwoCuts.lean) |
| $8.79L-3.44$ | Small polygon, integer check in Python |

The proof gives **$S\ge N^9$ for $N\ge485{,}200{,}000$**, including all binary block sizes of at least 29 bits. The small polygon improves $N^8$ for $N\ge21$ since $21^{79}>2^{344}$. The $N=1$ case is immediate. The conjecture remains open here for $2\le N<485{,}200{,}000$.

The asymptotic lower exponent is $4+4\sqrt2\approx9.657$, with no restriction on the number of terms. [The matching upper bound](Audit.md#sharpness-for-the-two-cut-relaxation) applies only to the two-cut relaxation. The optimal exponent for the network problem is unknown.

See the [proof audit](Audit.md), [why the method falls short at two symbols](Audit.md#the-binary-alphabet), and [the upstream PR](https://github.com/xennygrimmato/math/pull/1). All logarithms below are base two.

## Binary grid

The geometric estimate falls short at $N=2$. A [separate Lean proof](binary388/README.md) gives $S\ge388$ for the binary network over every field. The conjecture asks for $2^9=512$. This proof does not use a spectral plane.

1. The [first stage](formal/README.md) bundles the equality wires into four blocks, derives constraints on the kernels of matrix slices and proves 373.
2. The [second stage](binary388/Result.lean) accounts for several overlaps together and reaches 388. See the [consumer](binary388/Consumer.lean) for an application and the axiom checks.

The result applies to the network model defined here. The [rank translation in §5](#5-matching-the-upstream-statement) concerns the geometric argument.

For a smaller example of how table placement affects the cost, see the [four-wire construction over the binary field](four-wire/README.md). It has a matching lower bound for every size of its fourth alphabet. Its scope is limited to those four wires.

## 1. Merge first

Each of nine rectangles has two diagonal equality wires, each with its own pair of legs. Even at a shared cell every leg has its own label. The target $G$ is the product of those 18 equalities. A row term contracts three local tables against pairwise bonds of dimensions $d_{01},d_{02},d_{12}$. Its charge is $2^{c_t}=d_{01}d_{02}d_{12}$. Columns work the same way. See [Tulsyan's definitions, §1](https://github.com/xennygrimmato/math/blob/2eaec2cca5ba6b9456c8713db59f165b78cc72cc/research/engine2-decorrelated.md#1-the-finite-problem-exactly).

Isolate row 0 from rows 1,2 and column 0 from columns 1,2. Mark the isolated class $-$ and the other class $+$. Each of the three possible pairs of row indices either crosses the cut (two choices) or stays inside $+$ (one choice). The same holds for columns.

| Row cut | Column cut | Wires | Action |
|---|---|---:|---|
| split | split | 8 | Four go from $--$ to $++$, four from $-+$ to $+-$ |
| split | same | 4 | Join $-+$ to $++$ |
| same | split | 4 | Join $+-$ to $++$ |
| same | same | 2 | Freeze both ends of each to one fixed symbol |

Freezing preserves the identity pointwise. Expand all bond assignments. Every row assignment contributes a product of two functions, one per side of the row cut. It may correlate different rectangles arbitrarily. Hence the sum $R$ of all row terms has a factorization with $r$ products, where $r$ is the total row charge. Similarly $C$ has $s$ products on the column cut. We have $R+C=G$ on the remaining legs and $r+s=S$. This step works for the larger model of arbitrary two-cut factorizations too.

## 2. A finite inequality for any placement

Use two row hubs at distance 2 and two column hubs at distance 2. Place each remaining leg separately in the plane. Write $w$ for total wire length and $m$ for an upper bound on **each** of the two sums of leg-to-hub distances. Let $2b$ bound the normalized mean width of the terminal set, with $b\ge1$.

Write $F=2^{H/2}$ for price $H$ in exponential units and put $F(0)=0$. At the row hubs $F(R)\le r$ by ordinary addition at two sites. Similarly $F(C)\le s$ at the column hubs. Move each grouped tensor to the terminals. Each value grows by at most $2^{mL/2}$. At the terminals EP gives

$$
F(G)^{1/b}\le F(R)^{1/b}+F(C)^{1/b}.
$$

Concavity gives $(x^{1/b}+y^{1/b})^b\le 2^{b-1}(x+y)$. The target is a product of independent wires, so $F(G)=2^{wL/2}$. Consequently

$$
\boxed{\log S\ge (w-m)L/2-(b-1).}
$$

The $+1$ comes from charging the two groups jointly. There is only one addition at the terminal placement. A separate selector per original term could cost much more.

## 3. Why the exponent exceeds nine

Take row hubs $(\pm1,0)$ and column hubs $(0,\pm1)$. A wire crossing both cuts extends diagonally. A wire crossing just one extends along that axis, with an offset toward the common hub of the other cut. In the large-distance limit the eight diagonal wires contribute $8/\sqrt2$ and the eight others contribute $8/2$ to the coefficient of $L$.

For the exact calculation choose $t\ge1$, $a=(t+1)/2$, $c=(a-1)/t$. Give an endpoint with row and column signs $i,j\in\lbrace -1,1\rbrace$ the position in this table.

| Wire crosses | Position | Number of endpoints |
|---|---|---:|
| Both | $(ia,ja)$ | 16 |
| Row only | $(ia,c)$ | 8 |
| Column only | $(c,ja)$ | 8 |

Every point lies in $[-a,a]^2$, so $b=2a$. The lengths are

$$
w=4Aa,\qquad
m=16\sqrt{(a-1)^2+a^2}+8\sqrt{(a-1)^2+c^2}+8\sqrt{a^2+(1-c)^2}
=2A\sqrt{t^2+1}.
$$

The last two radicals are $c\sqrt{t^2+1}$ and $(a/t)\sqrt{t^2+1}$. This is why the offset helps. With $X=AL$ the bound is $X(t+1-\sqrt{t^2+1})-t$. The choice $t=X/\sqrt{2X+1}$ gives $X-\sqrt{2X+1}$. We can improve the finite term by maximizing over $t$. For $N\ge2$ the stationary point is feasible,

$$
t=\frac{X-1}{\sqrt{2X-1}}\ge1,\qquad
\sqrt{t^2+1}=\frac{X}{\sqrt{2X-1}}.
$$

Substitution gives $X-\sqrt{2X-1}$. The function is concave in $t$. In particular for any $\epsilon>0$, $L\ge\max(1,2A/\epsilon^2)$ suffices for $S\ge N^{A-\epsilon}$.

## 4. Reducing the finite loss

A numerical search suggested shifting the row hubs to $(\pm1,z)$ and the column hubs to $(z,\pm1)$. We used a derivative-free simplex search on the nine real parameters below, maximizing the boxed expression near $L=29$ and $L=4.35$. Only the rational witnesses matter for the proof.

Use this closed tour, returning to vertex 0. Vertices 0, 6, 2 and 4 serve the four sign pairs $--,-+,+-,++$ on wires split both ways. For row-only wires use 7 and 3 in sign order. For column-only wires use 1 and 5.

$$
(B,B),\ (s,r),\ (u,v),\ (p,q),\ (D,D),\ (q,p),\ (v,u),\ (r,s).
$$

| Witness | $D$ | $B$ | $u$ | $v$ | $p$ | $q$ | $r$ | $s$ | $z$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Large | 2.021 | −7.734 | 5.307 | −4.550 | 2.747 | .947 | −5.665 | .891 | .876 |
| Original PR | 2 | −7.75 | 5.32 | −4.56 | 2.75 | .95 | −5.68 | .875 | .875 |
| Small | 1.138 | −3.043 | 2.451 | −1.837 | 1.246 | .973 | −2.168 | .953 | .949 |

Twice the range of any projection is bounded by the total variation along the tour. Thus a tour of length $P$ allows $b=P/4$, even without checking convexity. The large certificate gives $w\ge178.2397167272$, $m\le159.588675798$ and $b\le10.39226$. The original PR certificate has a slightly steeper slope, but the large certificate crosses $9L$ sooner. For the large certificate it suffices that $L\ge28.854$. The final integer comparison uses $485200000^{500}\ge2^{14427}$. The smaller witness gives $(w-m)/2\ge8.79$ and $b\le4.44$.

## 5. Matching the upstream statement

[Grid33TwoCuts.lean](Grid33TwoCuts.lean) uses the exact cuts and tensor of Tulsyan's `Grid33.rankSum_ge`. Group an arbitrary list of summands by the cheaper cut for each term. The two resulting ranks sum to at most the original sum of minima. A basis for each column space gives a rank factorization. Each product in that factorization is a relaxed network with all bond dimensions one. Reversing the order of both axes identifies Tulsyan's singleton 2 with singleton 0 here. Lean checks the wire bijection, the two cuts and equality of the target tensors under this relabeling.

[RankBounds.lean](bridge/RankBounds.lean) supplies the prices and proves the square, linear, asymptotic and large-alphabet ninth-power bounds for this sum of minimum ranks over any field. The last theorem also includes alphabet sizes zero and one. The implication from the rank sum to network cost uses the incident bond bound. The direct argument in §1 also proves the network bound without an appeal to matrix rank.

## Reproduce

After the [repository setup](../../README.md#reproduce-locally), run

```sh
nix develop --command ./research/tulsyan/check
python3 -B research/tulsyan/audit.py
```

The first command runs the Python audit and five Lean modules with the price interface as a parameter. The second command also works on its own. It generates edges by enumerating unordered pairs of cells, counts the four types and encloses all distances with integer square roots. The Lean model uses rectangles and diagonals instead.

To include the proof of the price interface, prepare the [pinned dependencies](bridge/README.md#reproduction) and run the first command below. The second command also checks the rank bounds against [Tulsyan's repository](https://github.com/xennygrimmato/math/tree/2eaec2cca5ba6b9456c8713db59f165b78cc72cc). Supply its Lean directory as the last argument.

~~~sh
nix develop --command check-bridge full
nix develop --command check-bridge full /path/to/math/lean
~~~

| File | What is checked |
|---|---|
| [Prices.lean](Prices.lean) | The generic EP assumptions, projection certificates, two-site addition, concavity and the finite bound |
| [Model.lean](Model.lean) | Grid indexing, freezing, local tables, expansion, mass and grouping, including empty groups |
| [Plane.lean](Plane.lean) | Both sums of distances, box and offset identities, scalar part of the binary obstruction |
| [Polygon.lean](Polygon.lean) | The large tour, every spoke and wire, rational estimates and the linear bound |
| [Theorem.lean](Theorem.lean) | Optimization, uniform exponent threshold and the finite $N^9$ result |
| [Grid33TwoCuts.lean](Grid33TwoCuts.lean) | Optional upstream rank theorem and original integer certificate |
| [Grid.lean](bridge/Grid.lean) | Instantiation with OpenAI's spectral plane and the four network bounds |
| [RankBounds.lean](bridge/RankBounds.lean) | The same four bounds on Tulsyan's sum of minimum ranks |

The exported bounds in both bridge modules require no `EP` argument. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. See the [audit](Audit.md) for model assumptions and remaining paper arguments.
