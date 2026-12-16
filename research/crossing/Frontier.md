# The tradeoff between pieces and width

Let $D=2^\lambda$ and $X=[x=v][y=u]$. Write $dX=\sum_{i=1}^J A_i$ over the rationals with $d\ne0$. Let $r_i,c_i$ bound the base-two log ranks across $xy|uv$ and $xu|yv$. Integer factorizations through strings of these lengths suffice. Discard zero pieces. We minimize $\rho=\max_i(r_i+c_i)/(4\lambda)$. Logs below are base two.

For a fixed cap $m$ on $J$, the **limiting optimum** is

$$\rho_m=\tfrac12 B_m,\qquad
 B_m=\min_{0=q_0\le q_1\le\cdots\le q_m=1}
 \max_{1\le j\le m}\left(\sqrt{1-q_{j-1}}+\sqrt{q_j}\right).$$

The lower bound uses only ranks. The matching construction meets the integer, bit-size and access conditions of [Appendix A, Definition 7](https://hexagonmath.org/pdf/2610.00577#page=27) for $m\ge2$. For one piece take the crossing itself, outside the strict $\rho<1$ condition.

| Cap | Limiting combined bits divided by $\lambda$ | $\rho_m$ |
|---:|---:|---:|
| 1 | 4 | 1 |
| 2 | $2+\sqrt2$ | 0.853553… |
| 3 | $16/5$ | 0.8 |
| 4 | 3.09066… | 0.77266… |
| unbounded, polynomially many | $2\sqrt2$ | 0.707106… |

## The lower bound from project 11

Use [M64375](../../.reference/alpoge/Arithmetic/project-11/src/P/M64375.lean) and [M00506](../../.reference/alpoge/Arithmetic/project-11/src/P/M00506.lean) with the Flat obtained in [Provenance.lean](Provenance.lean). Divide values by $\ln 2$. The axioms mono, mul, push, add together with the wire formulas w273235 and w372561 allow the following estimates.

* A product of independent equality wires has price the sum of their lengths times log dimensions. Local linear maps, including internal contractions, only decrease it. To see the network bound, start with the uncontracted pairs, group ports at each vertex, apply local matrices, and discard the one-dimensional outputs at internal vertices. Empty vertices add only scalar factors. Nonzero rescaling preserves price by applying the map and its inverse.
* At four sites on the unit circle, adding two nonzero tensors costs at most the maximum price plus four. The common binary diagonal in the add axiom can be made from four unit spokes by imposing equality at the center. Ignore zero partial sums.

This already bounds exact rational **cycles**. The four sites of an inscribed square give target price $4\lambda$. A cycle with the corpus budgets costs at most $2\sqrt2\,\lambda$. A balanced sum of $J$ cycles costs at most this plus $4\lceil\log J\rceil$, forcing exponentially many terms for every size asymptotically. This argument treats exact equality. It does not establish the much more robust modulo-one approximation theorem by itself.

For the SAT representations, vary the rectangle. Fix $a,b\ge0$, $a^2+b^2=1$. Place $x,y,v,u$ at $(a,b),(a,-b),(-a,-b),(-a,b)$. The crossing still costs $4\lambda$. A tensor of row log rank $w$ can be built by two arbitrary tables at $(\pm t,0)$, one rank wire of length $2t$, and four dimension-$D$ spokes. Its price is at most
$$4\lambda\sqrt{1-2at+t^2}+2tw.$$
The column counterpart uses $b$ and vertical hubs. This adapts the moving centers in [Euclidean geometry, Corollary 6.2](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=30) (EP). EP also gives this lower-bound argument over other fields.

For every point on that arc **some single piece** satisfies both
$$r_i/(2\lambda)+\delta\ge a,\quad c_i/(2\lambda)+\delta\ge b,\qquad
\delta=2/\sqrt\lambda+\log J/(2\lambda).$$
Otherwise group each piece by a failed coordinate. Rank subadditivity bounds the row group's log rank by $2\lambda(a-t)$ with $t=2/\sqrt\lambda$, and likewise for columns. Each nonempty group's price is at most $4\lambda-2\lambda t^2$ by $\sqrt{1+z}\le1+z/2$. Adding four cannot recover the target. Empty groups and zero sums only improve the bound. [Geometry.lean](Geometry.lean) checks the scalar contradiction. A single fixed square would only test $a=b$.

Parametrize the arc by $q=b^2$. The portion covered by each padded box is a closed interval, possibly empty. A finite cover yields a partition with at most $J$ intervals by always extending to the furthest right endpoint available at the current point. If stuck before 1, finiteness gives an uncovered gap. A box covering $[l,r]$ needs padded side sum at least $\sqrt{1-l}+\sqrt r$. Thus $\rho\ge B_m/2-\delta$ for $J\le m$. At budget $B$ the greedy next endpoint is $\min(1,(B-\sqrt{1-l})^2)$ for $B\ge\sqrt2$.

For two boxes use endpoints $0,1/2,1$. For three use $0,9/25,16/25,1$. In both lists each adjacent pair costs the displayed optimum, and each box containing any two listed points costs at least that much. Pigeonhole proves optimality. The three-piece lower calculation is also checked in Lean.

### A finite cost consequence

For arbitrary integer $D\ge2$ take $\lambda=\log D$. Let $R_i,C_i$ now be the **actual ranks**. For $0\le p\le1$, put $h=\sqrt{p^2+(1-p)^2}$, $a=p/h$, $b=(1-p)/h$. Then

$$\sum_i R_i^p C_i^{1-p}\ \ge\ D^{2h}.$$

Indeed, write $g_i=R_i^p C_i^{1-p}$ and $G=\sum g_i$. For each term either $R_i\le g_i D^{2a-2h}$ or $C_i\le g_i D^{2b-2h}$ by taking the weighted geometric mean. Split accordingly. If $G<D^{2h}$, both grouped ranks fall below the two thresholds $D^{2a},D^{2b}$ by a common strict factor. To amplify, first tensor the **original decomposition** $k$ times. Its weighted sum is $G^k$ by multiplicativity of matrix rank. Split this new list afresh. The two log-rank deficits are now at least $k\log(D^{2h}/G)$, contradicting the moving-center estimate with size $k\lambda$ and $t=2/\sqrt{k\lambda}$ for large $k$. No term-count hypothesis enters this argument.

At $p=1/2$ this gives $D^{\sqrt2}$ for [Bulgaru's exact cost](https://hexagonmath.org/pdf/2612.00814v2#page=1). His entry $X_{ik,jl}$ uses $(i,k,j,l)=(x,y,v,u)$, so partial transpose exchanges $y,u$ and the identity is our target. The geometric-mean cost has that exponent by his Theorem 1.1 upper bound using EP for the lower bound over arbitrary fields. This deduction does not settle his small-order or secant calculations. It also implies $\rho\ge1/\sqrt2-\log J/(2\lambda)$ immediately.

A tempting false extension is to replace each geometric mean by the cheaper rank in this finite result. That cost need not multiply under tensor products of different orientations. In fact [Singh](https://github.com/Arth-Singh/crossing-lower-bounds) gives $P(4)=7<4^{\sqrt2}$. The **asymptotic** statement for $P$ follows from EP by grouping and counting, as described in [the overview](README.md).

## Matching construction by summing shifts

Use [Appendix B, equations (46)–(56)](https://hexagonmath.org/pdf/2610.00577#page=30). Write $p(e)$ for the partition function, zero for negative input. Let $h$ be least with $p(h)\ge D$. Then $h=\Theta(\lambda^2)$. The paper indexes labels by partitions of $h$ and constructs shifts $A_s$ for $-2h\le s\le 2h$, summing to $h!X$. We use Lemmas 9 and 10 for this identity. [identity.py](identity.py) implements both orders of its integer operators by the normal-order recursion (O2).

Replace shifts $L\le s\le U$ by one piece. In (54) set $j=s+i$. The intermediate state is one partition of energy $e=j$. In (55) it has energy $e=2h-j$. For fixed state, **the entire factor containing $b$ is independent of $s$**. Both mode offsets are determined by $j$. Sum on the $a$ side before multiplying. For a monomial of weight $h'$ in $a$, replace its signed binomial by

$$\sum_{i=j-U}^{j-L}(-1)^i\binom{h+h'}i
=F(j-L)-F(j-U-1),\qquad
F(r)=(-1)^r\binom{h+h'-1}r,$$

with out-of-range values zero. This follows by Pascal's rule. Hence no shift tag is needed on the shared wire. The two index counts used by the planner are exactly

$$\sum_{e=\max(0,L)}^{2h+U}p(e),\qquad
\sum_{e=\max(0,-U)}^{2h-L}p(e).$$

Charge ceiling log of each, capped at $2\lambda$ by sending the entire input pair and using the piece entry on the other side. These are sufficient dimensions. Cancellation could reduce actual ranks. [budget.py](budget.py) uses Euler's partition recurrence, prefix sums and integer comparisons. Each cost is monotone under interval containment, so replacing the first group by the longest affordable prefix cannot increase the count needed for the remainder. Binary search gives the exact minimax budget **for this interval rule**. There is no floating-point dependence in the discrete planner.

Put $q=(2h-s)/(4h)$. If all shifts in a group have $q\in[l,r]$, (46) bounds the two widths by
$$2\lambda\sqrt{1-l}+O(\log(2\lambda)),\qquad 2\lambda\sqrt r+O(\log(2\lambda)).$$
Indeed the maximum energies are at most $4h(1-l),4hr$, there are at most $4h+1$ energies, and $c_{\rm HR}\sqrt h=\lambda+O(\log(2\lambda))$. The errors are uniform in the number of groups. Assign boundary points once and omit empty intervals. The discrete optimum is at least as good as this rounding of a continuous partition. This proves the matching upper bound.

### How quickly the optimum approaches the limit

$B_m-\sqrt2=\Theta(m^{-2})$. Here are details because the recurrence uses summability. Write $f(q)=\sqrt{1-q}+\sqrt q$. On $[1/4,3/4]$, $\sqrt2-f(q)$ is bounded above and below by positive constants times $(q-1/2)^2$ by Taylor's theorem. Also $(\sqrt q)'$ is bounded above and below by positive constants there. For budget $\sqrt2+\eta$, trim each interval to the central window $|q-1/2|\le\sqrt\eta$. Trimming only helps. The charge is $f(l)+\sqrt r-\sqrt l$, so a trimmed interval has length $O(\eta)$. Covering the window takes $\Omega(1/\sqrt\eta)$ intervals.

Conversely use steps of length at most $\eta$ inside the window. In each band at distance $[d,2d]$ on either side, starting at $d=\sqrt\eta$ and doubling, steps of a sufficiently small constant times $d^2$ suffice. Each band takes $O(1/d)$ intervals and the geometric sum is $O(1/\sqrt\eta)$. Outside the central half there is fixed slack and finitely many intervals suffice by uniform continuity. This proves both directions. In particular $O(\sqrt{\lambda/\log(2\lambda)})$ pieces suffice for additive logarithmic width error. For polynomially many pieces the padded-box lower bound only forces $\Omega(\lambda^{1/4})$ at that precision. Closing this finite gap is open here.
