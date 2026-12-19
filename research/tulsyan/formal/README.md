# Binary grid lower bound of 373

16 December 2026 · [Base model](../README.md#1-merge-first) · [Earlier audit](../Audit.md) · [Run checks](check)

This is the first stage of the [binary bound of 388](../binary388/README.md). Lean proves $S\ge373$ for the full binary grid over every field at this stage. The proof also works when only the two incident bonds at the isolated node are charged in each ordinary term.

## Exact scope

[Incident.lean](Incident.lean) defines three tables with the external legs of their own vertex and exactly their incident bond variables as arguments. For a row term, write $x_i$ for the restriction of a full assignment to row $i$. The value is

$$
\sum_{a<d_{01},\ b<d_{02},\ c<d_{12}}
 f_0(a,b,x_0) f_1(a,c,x_1) f_2(b,c,x_2).
$$

Column terms use the corresponding column restrictions. The hypotheses are a field $K$, an alphabet $A$ of cardinality two with decidable equality, two finite index types, one triangle of the indicated orientation per index, and exact equality of the sum to [the product of equality indicators](../Prices.lean#L25) on all 36 legs of [the full grid](../Model.lean#L10). All types in the final declarations are in Lean's `Type`. Bond dimensions are arbitrary natural numbers. Neither group has to be nonempty.

| Lean declaration in `BinaryGrid` | Conclusion |
|---|---|
| [`Triangle.charge373`](Incident.lean#L111) | $373\le\sum_t d_{01,t}d_{02,t}d_{12,t}=S$ |
| [`Triangle.incident373`](Incident.lean#L80) | $373\le\sum_t d_{01,t}d_{02,t}$, isolating node 0 in each orientation |
| [`grid373`](Bound.lean) | $373\le\texttt{total N}+\texttt{total P}$ for the more permissive [`Net`](../Model.lean#L71) |
| [`bundled373`](Bound.lean) | $373\le r+s$ for any pair of factorizations of the four-block array below, including padded ones |
| [`grid342`](Grid.lean), [`grid370`, `grid372`](Theorems.lean) | Intermediate bounds from the full `Net` identity, with separate proofs |

In `Net`, every vertex can see the full bond assignment and vertices 1 and 2 may see both sets of external legs jointly. For ordinary triangles, sum over $c$ inside the merged side and use a constant third table. The resulting mass is $d_{01}d_{02}$. If $d_{12}=0$, this can exceed the full charge. The full-charge theorem separately represents such a term by a zero-mass network.

## Proof boundary

The [grid model](../Model.lean), [three-slice argument](Flag.lean) and [integer bound](Budget.lean) feed the reduction below. The proof uses field automorphisms to obtain uniformity. It works without the [Euclidean price theorem](../bridge/README.md) or an external integer certificate. The [second stage](../binary388/README.md) strengthens the inequalities on the same slice data.

## 1. Full grid to slices

[Grid.lean](Grid.lean) uses an equivalence between `Fin 16` and functions from two bits to $A$. The four blocks in row-major order isolate row and column 0. In [`fill`](Grid.lean#L12), each of $AD,BC,BD,CD$ gets four wires. The two $DD$ wires have both ends fixed to a common symbol. On $CD$ the bit selecting the singleton column is the endpoint bit XOR the diagonal bit. One diagonal therefore needs the reverse equality direction. [`fill_match`](Grid.lean#L20) checks the full product directly, with no averaging over the frozen bits.

Label the blocks $a$, $b=(j,k)$, $c=(j',l)$ and $d=(a',k',l')$. The target becomes

$$
[a=a'][j=j'][k=k'][l=l'].
$$

For each orientation, index the products by the dependent sum of term indices and full bond states. Its cardinality equals the total mass. Locality permits arbitrary fixed labels in the other blocks. The row factors see $AB,CD$ respectively. The column factors see $BD,AC$ in that order. Their products sum to the displayed target entrywise. The three-slice proof in `Flag` now applies, giving 342 without extending the field.

For the stronger results [`contractFull`](Generic.lean#L36) weights each $d$ by $D_{a'}(k',l')$. Put $V=K^{16\times16}$ and $P(M)=I_{16}\otimes M$. The [slice condition](Slices.lean#L13) is

$$
\forall (D_i)_{i=0}^{15}\quad\exists Y,Z\quad\forall i,\qquad
 X_iY+ZW_i=P(D_i).
$$

$X_i$ has size $256\times r$ and $W_i$ has size $s\times256$. In particular $Y,Z$ are common to all inputs in one test. They may change between tests.

[Generic.lean](Generic.lean) lifts the original entrywise factorization to the fraction field of a polynomial ring in 256 variables and contracts there. This allows arbitrary coefficients in the extension. Mix both input families by the same matrix of variables. Its determinant is nonzero by [Mathlib's generic determinant lemma](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/LinearAlgebra/Matrix/MvPolynomial.lean). Prescribe slices before mixing using the inverse matrix. Every permutation of input rows renames the variables and fixes all original coefficients. [Symmetry.lean](Symmetry.lean) transports kernels and dimensions by the induced semilinear bijections. This gives uniform intersection dimensions through triples for both families and both transposes. It avoids any need to specialize a generic tuple back into a finite field.

## 2. The 370 proof

Use $L_i=\ker W_i$, $E_i=\ker X_i$. Let $z,\ell$ denote the single and pair dimensions of $L$, and $e,b,c$ the single, pair and triple dimensions of $E$. Put $d=b-c$, $m=z-e$. Primes denote the system with $(X,W)$ replaced by $(W^T,X^T)$. Rank-nullity and transpose invariance give $r+s=512-m-m'$ in [`costEq`](Expansion.lean#L82).

Write $[x]=16\lfloor x/16\rfloor$. [Units.lean](Units.lean) proves that a subspace stable under a cyclic column shift $F$ and projection $Q$ onto column zero is a product of 16 copies of one column space. Shift to zero, project and shift to any desired slot, then sum. This realizes all matrix units in any characteristic. For an overlap $B$ take the sum of $P(M)B$ over all matrices $M$. It is stable and contains $B$. If all these images lie in a fixed space of dimension at most $n$, this enlarged space has dimension at most $[n]$. Only the enlarged space needs to have dimension divisible by 16.

With $D_i=M$ and other slices zero, $X_iY$ acts as $P(M)$ on $L_i$ and $Y L_j\subset E_j$ for $j\ne i$. In [Slices.lean](Slices.lean), $X_i E_j$ has dimension $e-b$ and $X_i(E_j\cap E_k)$ has dimension $d$ for distinct indices. These bounds on fixed containers give, with $a=[2e-3d]$ and $w=[3e-5d]$,

$$
\ell\le[e-d],\qquad 3z\le256+\ell+a,\qquad
4z\le256+\ell+a+w.
$$

[Profiles.lean](Profiles.lean) adds $k$ spaces $L_0\cap L_i$ inside $L_0$. The overlap with the previous $j$ maps into a sum of $j$ images of pair intersections of the $E$ family, each of dimension $d$. Thus the sum of these $k$ spaces has dimension at least $k\ell-B_k$, where $B_k=\sum_{j=0}^{k-1}[jd]$. This proves $k\ell\le z+B_k$ for all $k\le15$.

For a common test vanishing at 0 and 1 put $T=\ker Y$, $t=\dim T$, $u=\dim\ker Z^T$. Mapping $L_0+L_1$ into $E_0+E_1$ gives $t\ge2m-\ell+d$. The transpose supplies the companion bound for $u$. Every $P(D_i)T$ lies in $\operatorname{im} Z$ of dimension $256-u$.

[Expansion.lean](Expansion.lean) chooses $I,F,Q,F^2,FQ,QF,Q^2$ on seven more inputs. Two rounds of adding the shifted and projected images stay inside $\operatorname{im} Z$. Thus $t+u\le256$. If $t+u\ge255$, one round is stationary and $[t,256-u]$ contains a multiple of 16. [Budget.lean](Budget.lean) then gives 370. The transpose uses the same test transposed, so the two budgets are simultaneous.

## 3. Extra constraints giving 372

**A shared pair.** In [`outer`](Slices.lean), take the last overlap $A=L_3\cap(L_0+L_1+L_2)$ and the corresponding $B$ interchanging 2 and 3. Each has dimension at least $4z-256-\ell-a=w-\delta$ where $\delta=256+\ell+a+w-4z$. Their enlarged spaces $H,G$ have dimension at most $w$. Both contain every matrix image of $L_2\cap L_3$, so $\dim(H\cap G)\ge16\lceil\ell/16\rceil$. On the other hand $A+B\subset H+G$ and $\dim(A\cap B)\le\ell$. Hence

$$
16\lceil\ell/16\rceil\le\ell+2\delta.
$$

**Many zeros.** Assume the test vanishes on 0, 1 and $k$ further indices in a set $J$. Add to $L_1$ the sum of $L_0\cap L_i$ for $i\in J\cup\{1\}$. The resulting space has dimension at least $z+k\ell-B_{k+1}$, since the intersection with $L_1$ costs at most $\ell$. Its image under $X_1Y$ has dimension at most $kd$. Indeed $X_1$ kills $E_1$ and each of the other $k$ contributions lands in $X_1(E_0\cap E_i)$. Passing to $Y$ costs at most $e$ further dimensions. [Stars.lean](Stars.lean) gives

$$
t\ge m+k(\ell-d)-B_{k+1}.
$$

Use $k=5,7$ on both sides. [Arithmetic.lean](Arithmetic.lean) proves the following implications by integer arithmetic.

| $m$ | 68 | 69 | 70 | 71 | 72 | $\ge73$ |
|---|---|---|---|---|---|---|
| Lower bound on $t$ | 112 | 122 | 128 | 134 | 136 | impossible |

With an identity on input 15 and zeros elsewhere, $t+u\le256$ implies $m+m'\le140$. This proves 372.

## 4. Why equality at 372 fails

[Bound.lean](Bound.lean) orders the scores $m\ge m'$ **before** choosing the test. Suppose their sum is at least 140. The table forces $m'\ge68$. Use the [probe](Equality.lean#L58) with $I,F,Q$ at indices 15, 14, 13 and zero elsewhere. We still have enough zeros for both bounds with $k=5,7$. Since $u\ge112$, necessarily $t\le144$.

* For $(72,68)$, the [integer boundary cases](Arithmetic.lean#L15) force $d=0$, and either $\ell\ge6$ or $\ell=0$ with $e=32,40$. A **separate** identity-only test permits $k=13$. Its kernel has dimension at least $72+13\ell$ and at most 144 by the same opposite score. This excludes $\ell\ge6$ without identifying kernels across tests. Back at the probe, the image of $L_0+L_1+L_2$ under $Y$ has dimension at most $3e$. Hence $t\ge3m-\ell-a$, excluding $e=32$ since this gives 152. That leaves $e=40$, $z=112$, and $t=144$ by the original two-zero bound.
* For $(71,69)$, $t=134$ and $u=122$. For $(70,70)$, $t=u=128$. In the latter case [`refinedTable`](Arithmetic.lean#L20) forces $(e,d,\ell)=(46,4,16)$ and $z=116$.

In every remaining case $t+u=256$. Since $T\subset\operatorname{im} Z$ this gives equality of the two spaces. Consequently $T$ is stable under $F,Q$, excluding $t=134$. Both remaining cases have $\delta=0$ and $w=112$. The last overlap $A$ equals its enlarged space $H$ by dimension, so $T\cap A$ is also stable. The [rigidity calculation](Equality.lean#L69) gives

$$
112-e\le\dim(T\cap A)\le t-m+\ell.
$$

Indeed $Y A\subset E_3$, and $T\cap L_0$ already takes at least $m$ dimensions in $T$ with at most $\ell$ shared with $A$. The intervals are $[72,72]$ for $(72,68)$ and $[66,74]$ for $(70,70)$. Neither contains a multiple of 16. Thus $m+m'\le139$ and $r+s\ge373$.

## 5. Attempts to falsify and remaining obligations

* [audit.py](audit.py) generates edges independently as pairs of cells in distinct rows and columns. It checks the five bundle sizes for every singleton pair. The Lean theorems use the fixed pair $(0,0)$, which suffices for $S$. I did not formalize relabeling to the other eight pairs or a six-rank simultaneous corollary.
* The audit exhausts all relevant integer profiles for the exclusion of cost 372. From pair and triple one gets $3m\le256$, and combining the unrounded seven and triple bounds gives $20m+6e\le1792$. The search uses these finite ranges and checks every allowed $\ell$. Lean instead uses `omega` and finite case splits. The Python results are diagnostic only.
* A scalar witness at 373 survives the tested inequalities. Take $(m,t,e,d,\ell)=(70,129,45,3,14)$ and $(69,122,46,4,20)$ on the two sides. The audit checks even the inner bounds through 15 and the corresponding many-zero budgets. The fourth inequalities are strict and $t+u=251$, bypassing both stationarity tests. These numbers give no construction of subspaces or network. Improving the argument requires further constraints, for example on how several distinct probes act on the same kernel families.
* There are **no outstanding assumptions for 342, 370, 372 or 373** beyond the stated network hypotheses. [Tulsyan's separate Lean rank-sum formulation](../README.md#5-matching-the-upstream-statement) and the geometric placement calculation are outside these checks. A rank-sum corollary in the external API would require a formal translation of cheaper-cut rank factorizations into these products. The unrestricted binary ninth power remains open here.

## Reproduce

From the repository root after [project setup](../../../README.md#reproduce-locally), run

~~~sh
nix develop --command ./research/tulsyan/formal/check
python3 -B research/tulsyan/formal/audit.py
~~~

The first command includes the second. I ran [the launcher](check) with the pinned Nix Lean 4.34.1 binaries directly on PATH and the prepared project-11 Mathlib checkout at `d13f23b723b8a846827a245b89c10fc7d3f11612`. It reads the existing package paths, uses two Lean threads and a fresh private output directory, compiles the parent Prices and Model modules and every local module with warnings as errors, and imports the result in a fresh consumer. It needs neither the other investigation directories nor the OpenAI build cache.

The clean run and the Python audit passed. The consumer prints the full types of the three main network results and checks the output of `#print axioms` on all four grid bounds and both ordinary triangle theorems. Every printed dependency list was exactly `[propext, Classical.choice, Quot.sound]`. The proofs use no `sorry`, `native_decide` or new axioms.
