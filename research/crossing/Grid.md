# What if one decomposition handles the whole grid?

**Update.** [Two cuts of the 3×3 grid](../tulsyan/README.md) improves the unrestricted 3×3 exponent below from $6\sqrt2$ to $4+4\sqrt2$. The result for growing grids with few summands below addresses a separate question.

The original argument uses the full Hilbert-space price theorem. The plane supplied by project 11 alone would require a further argument. The proof below is a research derivation, with the coordinate and scalar inequalities checked separately.

Take a $g\times g$ grid and $Q=\binom g2^2$. Put two independent crossing wires of dimension $D$ on each rectangle, one along each diagonal. Every wire has its own two output indices, even when several ends meet at the same cell. Put $\lambda=\log_2 D$. Write the resulting tensor as a sum of $J$ tensors. Each summand may choose **one** of two networks.

* A row network has an arbitrary local tensor for each row, with all the external legs in that row. Internal pairwise bonds connect rows.
* A column network has the analogous freedom on columns.

Charge $c_i$ for term $i$, the sum of log dimensions over its internal bonds, counting each bond once. Larger certified costs also work. This permits arbitrary correlations among rectangles. Scalar weights can be absorbed locally. Use exact equality over a field, with any nonzero overall scale. This is the cost convention of [Tulsyan §4.4, Conjecture 4.15](https://hexagonmath.org/pdf/2611.00149v1#page=12). In the SAT paper the total $U$ counts each bond **twice**.

**Claims**, conditional on [Euclidean prices, Theorem 1.1](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf) (EP).

1. Along any family with $Q\lambda\to\infty$ and $\log_2 J=o(Q\lambda)$,
   $$\max_i c_i\ \ge\ (\sqrt2-o(1)) Q\lambda.$$
   This gives $\rho\ge1/\sqrt2$ in the grid normalization $c/(2Q\lambda)$. The product of Appendix B pieces matches this to leading order as $\lambda\to\infty$, by taking the cheaper global orientation separately for every profile.
2. For the $3\times3$ grid, **without any restriction on $J$**,
   $$\log_2\sum_i 2^{c_i}\ \ge\ 6\sqrt2\,\lambda-24\sqrt\lambda.$$
   Thus for every fixed $\epsilon<6\sqrt2-8$ and all sufficiently large $D$, the sum is at least $D^{8+\epsilon}$. This clears the exponent 8 from the two-cut method in Theorem 4.11. The conjectured $D^9$ remains open here. The displayed finite error is deliberately loose. The existing $D^8$ bound can be stronger at ordinary sizes.

## Proof

Write $H$ for the EP price in bits. Three properties matter. Independent wires add length times log dimension, local linear maps cannot increase price, and for tensors on the same set $S$ of sites with $W=W(S)>0$,

$$H\left(\sum_i T_i\right)\le W\log_2\sum_i 2^{H(T_i)/W}.$$

Indeed, the sum is a restriction of the direct sum, and the spectral point $2^{H/W}$ adds on direct sums. $W$ is the normalized mean width. For a triangle it is half its perimeter. Omit zero tensors or zero groups, including cancellation to zero. The theorem allows unused parties, grouping at a site, and evaluating the same tensor at different placements.

**First group the summands.** Take two orthogonal sets of standard basis vectors $e_i,f_j$. Temporarily place all legs of row $i$ at $e_i/\sqrt2$. Distinct row hubs have distance one. Each row summand costs at most $c_i$ here. Its arbitrary local tensors are maps on the incident bond indices. Thus the *entire row sum* has price at most

$$A_R=W_H\log_2\sum_{i\text{ row}}2^{c_i/W_H},$$

where $W_H$ is the width of the hub simplex. Do the same independently for the columns at $f_j/\sqrt2$. Write $A=\max(A_R,A_C)$ over nonempty groups. Scaling the hub placements by $t>0$ multiplies these bounds by $t$.

**Give each wire end its own position.** For the leg in cell $(i,j)$ whose partner is in $(k,l)$ choose

$$x_{ij,kl}=(e_i-e_k+f_j-f_l)/2.$$

Each has norm one and its partner is antipodal. Both candidate hubs have the same distance to that leg,

$$\left\|x_{ij,kl}-t e_i/\sqrt2\right\|
=\left\|x_{ij,kl}-t f_j/\sqrt2\right\|
=\sqrt{1-t/\sqrt2+t^2/2}.$$

A whole cell placed at one point would lose the antipodal property. Here each original external leg can be sent separately from its hub by a dimension-$D$ wire, using local contraction at that hub. **Do this once per grouped sum.** There is no need to transmit an individual term selector to every terminal.

At the terminal placement the target costs $4X$ for $X=Q\lambda$. Adding the two relocated groups costs at most one binary selector of price $W_T$, the width of the terminal set. A star from the origin gives $W_T\le4Q$. Therefore

$$4X\le 4X\sqrt{1-t/\sqrt2+t^2/2}+tA+W_T,\qquad
\sqrt2 X\le A+Xt+W_T/t.$$

The second inequality uses $\sqrt{1+z}\le1+z/2$. This is where a small inward motion measures both choices of merge at once.

For three rows the hub triangle has $W_H=3/2$, so $A\le(3/2)\log_2\sum_i2^{c_i}$ since $c_i\ge0$. Substitute $X=9\lambda$, $W_T\le36$ and $t=2/\sqrt\lambda$ for claim 2. Charging one bit of selector cost per hub bit here would incorrectly set $W_H=1$.

For fixed $g$ use $A\le\max c_i+W_H\log_2 J$ and $t=1/\sqrt X$. To make this uniform for **growing grids**, fix any $h\ge2$. Independently color rows and columns with $h$ colors. Keep only rectangles whose two row colors and two column colors are both distinct. Some coloring keeps at least $(1-1/h)^2 Q$ rectangles by expectation. Fix both ends of every discarded wire to one label. This is a local restriction for either network, and the remaining target is exactly the retained product. Place hubs and legs by color in the preceding proof, allowing repeated positions. Unused hub colors are harmless. Every bond still has length at most one. Now $W_H\le h$ by a star, $W_T\le h^2(h-1)^2$ by counting distinct terminal vectors. With $X$ updated to the retained count times $\lambda$, divide by $Q\lambda$, take a limit inferior, then let $h$ grow. This proves claim 1 without a hidden dependence on $g$.

## Attempts to break the argument

* Moving all the legs **after** grouping is valid only because the external legs are still independent tensor indices. One can first take a sum on grouped tensor spaces and then apply the same linear map that sends its coordinates to the terminals. A table already contracted into the crossing, or a promise on the allowed input tables, can remove that freedom.
* A selector added at the terminals for every original term would cost $W_T\log J$. That loses the unrestricted result. Direct-sum additivity at the three hubs is essential there. The local rational Flat's binary addition inequality alone does not supply that exact formula.
* This argument charges pairwise bonds of a row or column network. It does not cover a term with an unrelated grouping, or global computation shared across exponentially many terms. In particular a change to the cost of evaluating a sum can matter even when every individual network is expensive.
* As a check, $g=2$ gives the ordinary common-rank exponent $\sqrt2$. A fixed three-color projection on growing grids would lose a constant fraction of rectangles. The order of limits in the proof avoids that loss.

[Grid.lean](Grid.lean) verifies the spoke formula given its norm and dot products and the final scalar implications given the price bound. [test_grid.py](test_grid.py) checks the oriented indexing for sizes 2 through 8. The argument invoking EP and the uniform coloring proof are on paper.
