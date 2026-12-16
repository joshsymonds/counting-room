# Crossing two wires in counting-room

Two independent messages must reach opposite corners. The arithmetic construction asks how cheaply four separate corners can do this. The SAT algorithm can first combine an entire row into a single computer, or instead combine each column. It gets to make that choice again for each term in a signed sum. This difference survives even for three-bit messages.

**Outcome.** The geometry predicts a precise price for limiting the number of pieces. It also gives evidence against a more ambitious shortcut, allowing arbitrary correlations between rectangles. I found a reduction in the number of profiles the algorithm enumerates, with no improvement to its asymptotic SAT time bound. Nothing here decides P versus NP.

* [Width versus number of pieces](Frontier.md) derives the optimal leading cost for every fixed cap. Two pieces need $(2+\sqrt2)\lambda+o(\lambda)$ combined bits at optimum. Three need $3.2\lambda+o(\lambda)$. It also gives a finite weighted rank inequality.
* [Whole grids](Grid.md) derives a lower bound even if all rectangles are processed jointly. For three rows and three columns it gives an asymptotic exponent of at least $6\sqrt2\approx8.485$ for the sum of exponentiated costs, toward a conjecture of 9. The [two-cut follow-up](../tulsyan/README.md) raises that exponent to $4+4\sqrt2\approx9.657$.
* [The actual recurrence](Recurrence.md) counts the profile choices, construction, coefficient lengths, grouping search, query simulation and outer counting reductions. It gives a schedule using only two choices per rectangle at the top.

The proofs in these notes are my deductions, subject to review. They use published or posted results as specified below. The Lean files check only the portions listed at the end.

## 1. What the corpus proves

Let $\lambda=N$, $D=2^N$. The input to [M32970, lines 11–33](../../.reference/alpoge/Arithmetic/project-11/src/P/M32970.lean#L11) is a function from four corners to an alphabet of size $D$. In cyclic order write it as $(x,y,v,u)$. Then w747749 is $X=[x=v][y=u]$. The SAT paper lists $(x,y,u,v)$ in reading order.

A single w737099 chooses integers $0\le p\le N$, $h\ge0$ and four independent tables with entries in $\{-1,0,1\}$. Its v080867 value is

$$2^{-h}\sum_{a,b<2^p}\sum_{c,d<2^{N-p}}
 F_0(x,a,c) F_1(y,a,d) F_2(v,b,d) F_3(u,b,c).$$

Indices start at zero. The total internal edge width is $2N$. Each term may choose its own parameters and tables, independent of the input.

[M91195](../../.reference/alpoge/Arithmetic/project-11/src/P/M91195.lean) proves w357961.v810778.w423685 of type w026558. There exist a real $\delta>0$ and a natural $C$ such that for **arbitrarily large** $N$, for **every** natural $J\le2^{\delta N}$, no such terms $T_i$ and arbitrary integer-valued function $Z$ satisfy, simultaneously at every input,

$$\left|2^{-CN}X-\sum_{i=1}^J T_i-Z\right|\le2^{-2CN}.$$

This is pointwise approximation modulo one. The scale matters because unscaled $X$ itself vanishes modulo one. The separate w856709 uses half the target and another tolerance. The theorem has no uniform construction, time or table-access assumption. I use the declaration as the attribution unit for this corpus. It does not identify the author of an individual proof.

The local path to geometry runs through [M84683](../../.reference/alpoge/Arithmetic/project-11/src/P/M84683.lean#L53), giving a strict four-point inequality, and [M16933](../../.reference/alpoge/Arithmetic/project-11/src/P/M16933.lean#L14), giving a [Flat](../../.reference/alpoge/Arithmetic/project-11/src/P/M82827.lean#L13). [Provenance.lean](Provenance.lean) checks this implication from the actual theorem. [Frontier.md](Frontier.md) uses the resulting rational tensor prices for exact identities.

## 2. Reconstructing the eight squares

Source throughout is [Claude, A $2^{o(n)}$ Time Algorithm for 3-SAT, §§2.4–2.5](https://hexagonmath.org/pdf/2610.00577), [§4, equations (27)–(32) and Lemma 2](https://hexagonmath.org/pdf/2610.00577#page=16). For three-bit blocks set

$$\phi(p,q)=\sum_{i\le j}p_iq_j+q_1p_2p_3+p_1q_2p_3+p_1p_2q_3,\quad
\psi_k(p,q)=[p\oplus q=k]\,(-1)^{\phi(p,q)}.$$

The classical eight squares are the squares of $\sum_{p,q}\psi_k(p,q)a_pb_q$ for the eight choices of $k$. Their sum is $(\sum a_p^2)(\sum b_q^2)$. The needed polarized identity is

$$R=\sum_k\psi_k(x,y)\psi_k(v,u),\quad
 C=\sum_k\psi_k(x,u)\psi_k(v,y),\quad R+C=2X.$$

Both vanish unless the four-way XOR is zero. In that case $y=u$ forces $x=v$ and both terms equal one. If $y\ne u$ the two sign products cancel by (28). The argument order is essential. [Blocks.lean](Blocks.lean) checks all 4096 inputs against w747749 using kernel reduction.

Append zeros on the right to form $t=\lceil\lambda/3\rceil$ blocks. Take the coefficients $A_i$ of $\prod_s(R_s+z C_s)$. Evaluating at one gives $\sum A_i=2^t X$. Multiplying these degree-one polynomials takes polynomial time and $|A_i|\le\binom ti$. For any fixed choice of $i$ column blocks, send three bits on each favorable block and six on each other one. Include a $t$-bit mask selecting those blocks. Forwarding the entire pair is always allowed. The two certified lengths are

$$r_i=\min(2\lambda,4t+3i),\qquad c_i=\min(2\lambda,7t-3i).$$

The factors are polynomial-time integer functions of magnitude at most $2^t$. This gives $r_i+c_i\le11\lambda/3+8$, hence $\rho=11/12$ in the paper's normalization. Appendix B's graded operators improve this to $\rho=1/\sqrt2$ with more expensive access. The eight-square construction alone does not give the strongest theorem.

## 3. Why there is no contradiction

**A direct three-bit test.** A single ring has row rank at most $2^{2(N-p)}$ and column rank at most $2^{2p}$ by cutting the two bonds across each split. Its rank product is at most $D^2$. Write $H_{(x,u),k}=\psi_k(x,u)$. The columns have disjoint supports of size eight, so $H^\top H=8I$. On the row cut with the second pair ordered $(v,u)$, $R$ is $HH^\top$ of rank 8. On the column cut with the second pair ordered $(v,y)$, $C$ is $HH^\top$ and $R=2I-HH^\top$. The latter has eigenvalues 2 and $-6$, hence rank 64 over the rationals. Thus $R$ alone has rank product 512, well beyond 64. Swapping $y,u$ proves the corresponding statement for $C$. This already violates the ring constraint before any asymptotics.

| Issue | Arithmetic four-cycle | SAT decomposition |
|---|---|---|
| Local data | One table per corner, fixed incident bonds | Arbitrary joint table for each merged pair, with a separate factorization for the other cut |
| Budget | Four bonds totaling $2\lambda$ bits in one simultaneous realization | Two alternative index lengths with sum at most $4\rho\lambda+O(\log(2\lambda))$ |
| Equality | Tiny real error allowed, arbitrary integer offsets at each input | Exact integer multiple, recovered by exact division |
| Coefficients | Signs and dyadic denominators | Signed integers of polynomial bit length, common multiplier |
| Computational requirement | Even a nonuniform representation is forbidden at the stated sizes | Few explicit pieces and factors with bounded access time, then a paid sum over profiles |

The paired computations need only represent the same tensor. They need not arise from any common four-site circuit. Conversely, if every term were cheap across one fixed cut, rank subadditivity would already force some term to spend at least $2\lambda-\log J$ bits there. The grid expands one choice per rectangle, then picks **one global orientation for each full profile**. Picking each rectangle's cheaper orientation independently would generally destroy the merge.

**Testing the coefficient explanation.** Suppose instead that $dX$ has a polynomial-size exact ring decomposition with the same bonds, polynomial-bit integer local tables and $d\ge1$. Expand each local entry into signed binary planes, using the same plane index for an entire table. This costs at most a polynomial number $M$ of sign contractions after taking four products. Each contraction is an integer of magnitude at most $2^{2N}$. Fold $2^{-CN}/d$ and the plane powers into its scalar. Discard the integer part into $Z$ and truncate each fractional scalar after $2CN+2N+\lceil\log_2 M\rceil+1$ bits. Each retained bit gives an allowed dyadic term. The total error is below $2^{-2CN}$, contradicting M91195 along its infinite sequence. Thus large polynomial-bit signed coefficients and clearing a denominator alone cannot explain the escape. For exact rational identities the Flat argument even avoids size restrictions. Over finite fields one must check the scale is nonzero. Reducing $2X$ modulo two or $h!X$ modulo a small prime can erase the target.

## 4. Prior work and novelty audit

* [Naslund, Problem 12](https://arxiv.org/pdf/1701.04475v3#page=8) asks for superlinear growth of the restricted partition rank $P(D)$, counting rank-one terms allowed to choose either of the two cuts. Grouping by cut identifies it with the minimum **sum** of two ranks. The least possible maximum of those ranks lies between $P/2$ and $P$. [Singh's Lean project](https://github.com/Arth-Singh/crossing-lower-bounds) gives finite lower bounds and $P(4)=7$.
* [Appendix G](https://hexagonmath.org/pdf/2610.00577#page=45) relates this to noncommutative width and the minimum $s$ of products of bilinear forms representing $(\sum x_i^2)(\sum y_j^2)$ over the rationals, with $s\le P\le4s$. [Hrubeš 2024, Theorem 12](https://eccc.weizmann.ac.il/report/2024/026/revision/1/download/#page=8) gives an exponent below 1.62 for the bilinear product problem, with a proof sketch. Two grouped pieces would give $\rho\approx(2+1.62)/4=0.905$ given appropriate explicit integer factors. A rank estimate alone does not supply the bit complexity. [Khoruzhii](https://lemmata.iol.berlin/crossing-decomposition) gives a related integral construction.
* [Euclidean geometry, Theorem 4.1 and Corollary 6.2](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=30) already gives the sharp common exponent $\sqrt2$ for equal wires, including border over the algebraic closure. Thus $P(D)=D^{\sqrt2+o(1)}$ by the factor-two comparison and padding or restriction. Also $P(D)\le\sum_i \min(R_i,C_i)\le J 2^{2\rho\lambda+O(\log(2\lambda))}$ for Definition 7 rank bounds. This immediately rules out $\rho<1/\sqrt2$. **That barrier is a corollary of existing work.** [Sra](https://hexagonmath.org/pdf/2611.01066v1) develops related multiquadratic bounds.
* [Brito](https://hexagonmath.org/pdf/2610.00692v1) analyzes the exponent in a restricted graded family. [Majdoddin, Theorem 4.13 and §4.8](https://arxiv.org/pdf/2610.41622) gives a $1/\log_2 K$ exponent floor per edge bit for his grid algorithms, with product and merge restrictions. Proposition 4.24 gives $2/3$ under concavity and window hypotheses. [Tulsyan §4](https://hexagonmath.org/pdf/2611.00149v1#page=9) obtains a general single-crossing floor of $1/2$ by rank, considers more groupings, and separates the case of correlated whole levels. The grid proof here uses an external theorem that gives prices on higher-dimensional spaces.
* [Bulgaru, Theorem 1.1 and §15](https://hexagonmath.org/pdf/2612.00814v2) studies the sum of geometric means and explicitly considers grouping bosonic coefficients of sublinear diameter. Grouping per se has precedent. The questions here concern arbitrary fixed caps, intervals allowed to span a constant fraction of the energy window, shared state labels, and the cost of full SAT profiles.

I did not find the precise fixed-cap formula, the grouped implementation and schedule, or the two whole-grid bounds in the sources checked. These are candidate extensions. Search coverage and priority are uncertain. The proofs rely on the cited results and have not undergone independent review.

## 5. Reproduction

Run from the repository root after the usual project fetch. The Lean checks reuse the pinned project 11 toolchain.

~~~sh
nix develop --command ./research/crossing/check
python3 -B research/crossing/budget.py
~~~

| Input bits | Weight $h$ | Original shifts | Smallest peak combined bits | Groups at that peak | Peak with cap 2 | Peak with cap 3 |
|---:|---:|---:|---:|---:|---:|---:|
| 32 | 128 | 513 | 106 | 13 | 117 | 112 |
| 64 | 417 | 1,669 | 199 | 30 | 227 | 212 |
| 128 | 1,459 | 5,837 | 384 | 31 | 448 | 424 |
| 256 | 5,371 | 21,485 | 749 | 58 | 886 | 836 |

These are exact integer counts of **certified index widths**. They are neither measured ranks nor SAT timings. At 256 bits the profile count falls from $21485^Q$ to $58^Q$ at the same width guarantee for $Q$ rectangles. Different actual row and column totals can still affect time.

[identity.py](identity.py) implements Lemma 2 coefficients and the separate Appendix B factors with interval sharing. [test_crossing.py](test_crossing.py) checks every one-bit input and interval, selected two-bit inputs and intervals, binomial cancellation, padding, and an independent dynamic program against the greedy planner. [test_grid.py](test_grid.py) checks terminal placements. [budget.py](budget.py) implements both the minimax and depth-dependent choices.

Lean checks the corpus theorem chain, the three-bit identity, a finite sum rearrangement, the moving-center scalar implication, the three-box calculation, and the grid arithmetic conditional on price inequalities. The declarations report only standard Lean axioms. The full network proofs, asymptotics and recurrence are mathematical arguments here. No end-to-end solver was built or timed.

The [SAT PDF](https://hexagonmath.org/pdf/2610.00577) used here is v1, SHA-256 85034e06e1d058aa4ed7d895c226ae755ebd3a5c6614b07ba14981915c4f7360.
