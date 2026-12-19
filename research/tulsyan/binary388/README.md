# A checked binary lower bound of 388

For a two-symbol alphabet over any field, [Result.lean](Result.lean) proves that the exact 3×3 grid costs **at least 388**. The eighth-power bound gives 256 here. [Tulsyan’s Conjecture 4.15](https://hexagonmath.org/pdf/2611.00149v1#page=12) asks for 512. The gap to that target is 124.

The proof starts with the [reduction to slices](../formal/README.md) and counts overlaps among the kernels of those slices. Some overlaps have to fit into the same space. Accounting for them together strengthens the earlier bound of 373. The proof works in characteristic two and uses no Euclidean price assumption.

For a short review, start with the [network definition](../formal/Incident.lean), the [final inequalities](Result.lean) and the [consumer](Consumer.lean). The consumer applies the bound to rule out a cost of at most 387. The formal statement uses Counting Room’s network definitions. A translation of this binary result into Tulsyan’s own Lean rank API remains separate.

## What the declarations say

All names below are in `BinaryGrid`. The network theorems quantify over a field, a finite alphabet with decidable equality and cardinality two, and arbitrary finite families of row and column terms, all in Lean's `Type`. They require an exact identity of functions on all assignments.

| Declaration | Quantity at least 388 |
|---|---|
| `Triangle.charge388` | Sum of $d_{01}d_{02}d_{12}$ over all terms |
| `Triangle.incident388` | Sum of $d_{01}d_{02}$, isolating node 0 in each orientation |
| `Triangle.minimum388` | Sum of the **termwise** minima of the two bills |
| `grid388` | Total mass of the more permissive row and column `Net` families |
| `bundled388` | $r+s$ for any two product factorizations satisfying the bundled entry identity, including padding |

[Model.lean](../Model.lean) indexes the nine rectangles and both diagonals. [Prices.lean](../Prices.lean) defines the product of equality indicators. Each end of each of the 18 wires has its own binary label, including all four legs incident to a given cell. [Incident.lean](../formal/Incident.lean) restricts each vertex to its own external legs and two incident bonds. Fixing the two bonds at 0 lets the other two vertices contract their shared bond. If $d_{12}=0$ the term vanishes and the proof uses a zero-mass representative. Otherwise the saving against full charge is exactly $d_{01}d_{02}(d_{12}-1)$. The other two dimensions can also be zero.

Expanding **all** bond states gives exactly the charged number of three-local products, including products that vanish or cancel. Conversely each such product uses unit bonds. This charge-preserving interpretation is a paper observation. The Lean proof uses the cheaper contraction above. A `Net` allows every table to see all states and permits joint external dependence on the two-vertex side. An arbitrary product across the cut is allowed there. Splitting a joint table into genuinely local tables at the same price has no justification. The usual two-cut matrix rank corollary follows on paper by taking rank factorizations. Relabeling to other singleton pairs, translation to an external rank API and simultaneous six-rank claims are outside this check.

## Reduction and notation

The Lean inputs are [Grid.bundle and size](../formal/Grid.lean), [liftSlices, changeInputs, invertible and genericSymm](../formal/Generic.lean), [SymmetricRows.uniform and twistDim](../formal/Symmetry.lean), [FreeSlices and Regular](../formal/Slices.lean), [costEq](../formal/Expansion.lean), [room, incl and probe](../formal/Equality.lean) and the dimension and saturation lemmas of [Units.lean](../formal/Units.lean). In particular the proof does not require the scalar tables for 370–373.

Isolate row and column 0. Call their intersection $A$, the rest of the row $B$, the rest of the column $C$, and the residual square $D$. There are four wires each of types $AD,BC,BD,CD$ and two of type $DD$. Freeze both ends of both internal wires to one symbol. This keeps their coefficient 1 even in characteristic two. It can lose rank, but preserves the paid **lengths** as upper bounds. With four-bit words in each bundle the entry is

$$
\delta_{a,a'}\delta_{j,j'}\delta_{k,k'}\delta_{l,l'}
\quad\text{at}\quad
(a,(j,k),(j',l),(a',k',l')).
$$

Contracting the last argument and changing the basis of the first gives, for every prescription of sixteen $16\times16$ matrices $M_i$, common matrices $Y,Z$ with

$$
X_iY+ZW_i=I_{16}\otimes M_i.
$$

The factor lengths are $r,s$, and the middle space $V$ has dimension 256. Transposition exchanges the sides with the **same** prescription transposed. The basis matrix consists of independent indeterminates over the original field. Its determinant is nonzero in the fraction field. Permutations of inputs act by field automorphisms. [Sums.lean](Sums.lean) transports **sums** of kernels under these twists, including the inverse implication for membership. Equal cardinalities suffice. Neither minimal factors nor points generic over a small base field are needed.

Write $L_i=\ker W_i$, $E_i=\ker X_i$. Let $z,\ell$ be dimensions of a single $L$ and a pair intersection, and $e,b,c$ the dimensions of single, double and triple $E$ intersections. Use

$$
d=b-c,\quad A_*=e-b,\quad m=z-e,\quad
D_n=\dim\sum_{i=1}^n L_i,\quad B_n=\dim\sum_{i=1}^n E_i-e,
\quad x=D_3,\quad g=3z-\ell-x,\quad w=z+x-256.
$$

The code uses the **raw** coefficient sum dimension $B_n+e$ as `B n`. Here $B_1=0,B_2=A_*,B_3\le 2A_*-d$ by counting two pair intersections in the third kernel. Retaining $c$ matters. Using $b=d$ throughout would treat triple intersections as zero. Primes refer to the transpose system. Rank-nullity gives $r+s=512-m-m'$ exactly.

## Proof and where dimensions are lost

All inequalities used for 388 in this section have Lean proofs. Write $[y]=16\lfloor y/16\rfloor$ and $\lceil y\rceil_{16}=16\lceil y/16\rceil$. Every rounding down below uses **all** matrix actions inside a fixed container. For an arbitrary subspace, divisibility by 16 need not hold.

**One fresh input.** At a distinguished input $i$ prescribe $M$, with zero elsewhere. Then $Y L_j\subset E_j$ for $j\ne i$, while $X_iY$ acts as $I\otimes M$ on $L_i$. Put $I_{i,T}=L_i\cap\sum_{j\in T}L_j$, $Q_{i,T}=X_i(\sum_{j\in T}E_j)$ and $F_{i,T}=E_i\cap\sum_{j\in T}E_j$ for $i\notin T$, $n=1+|T|$. All images of $I_{i,T}$ lie in $Q_{i,T}$, of dimension $B_n$ by rank-nullity. Saturation by matrix units costs the rounding remainder, at most 15. Thus
$$
z+D_{n-1}-D_n\le[B_n],\qquad
\lceil\ell\rceil_{16}\le A_*.
$$
In particular $3m\le256$. Adding from the third through the $n$th sum and bounding the final sum by 256 gives
$$
u_n=\left\lceil\frac{x+(n-3)z-256}{n-3}\right\rceil_{16}\le B_n\qquad(4\le n\le8).
$$
This replaces every intermediate $[B_j]$ by $[B_n]$. The increments of $B$ decrease because the overlap of the fresh kernel increases under inclusion of the old set. Consequently [lengths](Sums.lean) saves information at six inputs by taking
$$
R=\max\{u_6,\lfloor(u_5+u_7)/2\rfloor,\lfloor(2u_5+u_8)/3\rfloor\}\le B_6.
$$
The integer floors here can each give away one unit compared with ceilings.

**Two orders of a triple.** [Shared.joint3](Shared.lean) adapts the four-input idea of [outer](../formal/Slices.lean). In one triple use two different last vertices. Both overlaps have dimension $g$ and their intersection is the pair of last kernels. Their saturated containers each have dimension at most $[2A_*-d]$ and intersect in at least $\lceil\ell\rceil_{16}$. Comparing the dimensions of the two sums gives
$$
2g-\ell+\lceil\ell\rceil_{16}\le 2[2A_*-d].
$$
For example the profile $(z,e,A_*,d,\ell,x)=(105,42,36,6,25,228)$ has $g=62$ and would require $131\le128$. The individual rounded bounds miss this loss.

**One common test.** Use `probe` with identity at 15, cyclic shift at 14, coordinate projection at 13, and zeros elsewhere. Write $t=\dim\ker Y$ and $t'=\dim\ker Z^t$. For any $U$ sent into $C$ the payment is $t\ge\dim U-\dim C$. We can lose $\dim C-\dim YU$ and the part of the kernel outside $U$. All payments now use these same $Y,Z$. Individual saturation tests above can have different lifts.

**Two overlaps and three vertices.** [Gains.lean](Gains.lean) checks the following inclusions. At one vertex use two sets of $n-1$ partners with $a$ common, covering $N-1$ partners. The sum of the two $Q$ spaces has dimension $B_N$. Replacing them by the two input overlaps loses at most $2(B_n-z-D_{n-1}+D_n)$. Their two output containers $F$ have dimension $e+B_{n-1}-B_n$ each, sharing at least $e+B_a-B_{a+1}$ for $a>0$, zero used otherwise. Subtracting gives the following lower bounds on the gain $v$ of the input sum over its container.

| $(n,N,a)$ | Lower bound |
|---|---|
| $(3,4,1)$ | $u_4-e-3A_*+2g$ |
| $(3,5,0)$ | $u_5-2e-2A_*+2g$ |
| $(4,5,2)$ | $u_5-e-5A_*+3d+2w$ |

Here $w$ replaces $z+x-D_4$, losing $256-D_4$ per occurrence. Only these three rows are needed. Apply each row at 0, 1, 2, putting the other two distinguished vertices in the first partner set. Summing the three selected spaces costs at most $3z-x=\ell+g$ in input dependencies. The output containers save at least $3b-c$, using the three shared pairs and subtracting the triple once. Thus $t\ge3v+x-3z+3b-c$. The argument would fail if the pair intersections were attributed to the actual images. Lean tracks the containers separately.

**Disjoint triples.** [Shared.disjoint](Shared.lean) intersects the sums on $012$ and $345$. The input intersection has dimension at least $2x-256$. Its output container has dimension $e+2B_3-B_6$. This gives $t\ge 2x-256-e-2(2A_*-d)+R$. The three replacements lose $256-D_6$, $2(2A_*-d-B_3)$ and $B_6-R$.

**Pair graphs and an additional overlap.** [Pairs.lean](Pairs.lean) counts the pair intersections. Set $a_k=\binom{k}{2}$. With $k$ old vertices the star of new pairs has dimension at least $k\ell-\sum_{j<k}[jd]$. Its overlap with the old graph costs at most $[a_kd]$. Indeed each old edge is carried into a double $E$ intersection, of image dimension $b-c=d$ under the new $X_i$. This applies to every matrix prescription at $i$. The inner star bound uses the same argument with one fixed endpoint. Therefore
$$
P_n=a_n\ell-\sum_{k=0}^{n-1}\left(\sum_{j<k}[jd]+[a_kd]\right)\le256.
$$
We keep signed increments, losing the improvement from truncating negative increments or maximizing over smaller stars. At the common zeros pay $a_nb$ for the output sum, ignoring any dependencies. Set $p=P_n-a_nb$, $H=p-[a_nd]$. Then $t\ge p$.

Choose the graph on $n\le10$ vertices from 1 through 10. Append **any** $U\subseteq L_0$ with container $C$. Its overlap with the graph again costs at most $[a_nd]$. We can also omit the graph, so
$$
t\ge \max(0,H)+\dim U-\dim C.
$$
Only vertex 0 has to be fresh. The partners defining $U$ may already be graph vertices. Use first $L_0$ itself, then the $(3,5,0)$ overlap sum at 0. This last step combines the two papers' tests. The graph sizes in [Scan.order](Scan.lean) are 10 for $d\le1$, 8 for 2, 7 for 3, 6 for 4 or 6, 5 for 5 or 7 and 4 otherwise. The proof uses one such graph per drop. The independent upper bound on $\ell$ uses [Scan.vertices](Scan.lean) with up to 14 vertices and no zero-test requirement.

## Integer check and the last unit

[Score.Test](Score.lean) records the inequalities in collected form. [Six.budget](Result.lean) constructs every hypothesis from the slices. [Six.score](Score.lean) proves
$$
t\ge 8m-372.
$$
Here is how the finite proof stays small.

* Suppose $t\le8m-373$. The single-space estimate forces $m\ge54$. The direct triple and pair bounds give $m\le85$. The apart and disjoint inequalities give $m\ge73+36d-12\ell$ after relaxing the roundings. Thus $\ell\ge3d-1$. The five-vertex count implies $10\ell\le256+20d$, giving $d\le26$. The first gain row and $x\le256$ give $z\le115+\ell-2d$.
* Sweep these 27 drops, the possible multiples $h=\lceil\ell\rceil_{16}$ and the resulting $z$ interval. For $\ell\le L$ and $c\ge k$ iterate lower bounds on $m,x$. For instance the disjoint inequality forces $3m\ge2x+R-5z+6d+4k+117$. The first two gain rows and the shared triple give lower bounds on $x$. The fourth-input row is used for rejection. Each update is monotone in the lower bounds it uses. [Scan.reject](Scan.lean) and [Score.sound](Score.lean) give the formulas and their implication.
* If the coarse rejection fails, split at $\ell=L$, distinguishing $c=0,1,\ge2$ as needed, and recurse on $L-1$. On exact cases use the graph payments and, if needed, split at $x+z=352$, where $u_4$ can jump. The caps of 18 updates and 8 refinements return **false** on exhaustion. They cannot silently discard a witness. The `decide +kernel` proof of `Six.checked` certifies success, and the proof of `score` shows a counterexample would force failure. The finite computation uses no evaluator axiom or external certificate.

By [Realizes.room](../formal/Equality.lean), $T=\ker Y\subseteq\operatorname{im}Z$ and $t+t'\le256$. Applying both budgets gives $m+m'\le125$. At 125 there is no room left, so $T=\operatorname{im}Z$ and $t=8m-372$. But the other two prescribed matrices then preserve $T$. The existing [stableDim](../formal/Units.lean) uses rotations and a coordinate projector to get all matrix units, forcing $16\mid t$. In fact $8m-372$ is 4 modulo 8. Hence $m+m'\le124$ and **$r+s\ge388$**. This uses exact stationarity only.

## Attempts to break or strengthen the bound

[Audit.lean](Audit.lean) checks the actual scalar predicates. In the order $(m,z,d,c,\ell,x,t)$, the pair
$(62,106,8,0,31,224,124)$ and $(63,113,4,0,16,251,132)$ passes both one-side tests and uses all 256 dimensions. Thus the final stability argument does work beyond the scalar budget.

Two copies of **$(62,112,2,0,8,255,128)$** pass `Test`, the room bound and the divisibility test at cost 388. [audit.py](audit.py) also tests this example against every graph order from 2 through 12 with all three displayed gains. Consequently a stronger conclusion needs additional information beyond these particular inequalities. None of these numbers constructs a tensor split, a network, or even a realizable subspace arrangement.

The Python check independently substitutes scalar data, without using the Lean search. It also counts wires at all nine choices of singleton pair. The following are **finite countertests to weakened inferences**. Each row satisfies the other collected tests, with room to spare so exact stationarity cannot be invoked. Here $c=0$ throughout and entries are $(m,z,d,\ell,x,t)$.

| Change | First side | Second side | Allowed scalar cost |
|---|---|---|---|
| Pay for the graph plus a single kernel and for the two overlaps separately, dropping the combined payment | $(62,114,8,31,238,120)$ | $(63,113,4,16,251,132)$ | 387 |
| Use only the direct $u_6$ for the disjoint triples | $(63,104,6,24,228,127)$ | same | 386 |
| Keep the separate rounded triple bound but drop the shared pair correction | $(62,106,8,31,223,122)$ | $(63,105,6,24,228,130)$ | 387 |

These examples isolate the role of each inequality. They give scalar profiles only. Realizing any of them by a network would require further work.

## Inputs and reproduction

Use the [repository setup](../../../README.md#reproduce-locally) to prepare Lean and Mathlib. The proof imports the parent grid modules and [first-stage lemmas](../formal/README.md). Project 11 supplies the Mathlib package paths. The binary check does not build the OpenAI proof or need the bridge cache.

Run the following from the repository root.

~~~sh
nix develop --command ./research/tulsyan/binary388/check
~~~

The [Python audit](audit.py) also runs separately with `python3 -B research/tulsyan/binary388/audit.py`. It checks the wiring and example profiles only.

The December 16 [check](check) used Lean **4.34.1** at `5045d0056413266e57c625dcd7c365b10e377c52` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The script builds with two threads and warnings as errors, imports [Consumer.lean](Consumer.lean) in a fresh process, checks the axiom reports and runs the scalar audit.

`#print axioms` reported **no axioms** for `Six.checked`, only `propext` for both scalar examples, and exactly `[propext, Classical.choice, Quot.sound]` for `Six.score`, `Six.budget`, `Six.slices388`, `bundled388`, `grid388` and all three triangle declarations. There is no `native_decide`, new axiom or `sorry`.
