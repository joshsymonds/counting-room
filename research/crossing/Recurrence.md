# What changes in the SAT bound?

All logs here are base two. The reference is [Claude, Appendix A, Lemma 8 and Theorem A](https://hexagonmath.org/pdf/2610.00577#page=27). The fixed schedule in the introductory proof of Proposition 3 is weaker. I use the faster schedule (40)–(45) and [Theorem D](https://hexagonmath.org/pdf/2610.00577#page=35). These are analytical costs, without a full implementation of the SAT solver.

## Cost of a crossing

For the grouped construction of [Frontier.md](Frontier.md) the common multiplier is $d=h!$, with $O(h\log h)$ bits. The planner uses $O(h)$ partition counts of $O(\lambda+\log h)$ bits, generated in $O(h^{3/2})$ integer additions and subtractions. Searching a budget takes at most $O(h\log(2h)\log(2\lambda))$ more comparisons and prefix differences over all trials. The greedy algorithm can stop when the cap is exceeded.

For **evaluating** a factor, use Appendix B's table algorithm. There are $\Delta\le(4h+1)p(4h)=2^{O(\lambda)}$ partition states. The tables indexed by a monomial, source and destination need at most $\Delta^3$ entries. In (O2), removing a part of the destination or source leaves the truncated range invariant. Each recurrence step adds at most $8h$ terms, with multipliers bounded by $4h\,2^{5h}$, and there are at most $h$ steps along a dependency chain. Collect equal monomials after each multiplication. The coefficient norms for the two operators before grouping are at most $2^{3h}$ and $h!$ respectively, as in the paper. Grouping adds at most $4h+1$ shifts. All entries, products and partial sums require $O(h^2)=O(\lambda^4)$ bits allowing a constant adjustment for small sizes. Full pair forwarding when a width is capped may require computing a whole entry by summing over states. The time including bit arithmetic stays $2^{O(\lambda)}$. The lazy Python evaluator is for verification at small sizes. In particular the 256-bit experiment evaluates **only counts**.

## One recursive call

Let $K=K_\ell$, $g=g_\ell$, $N=g^4\lambda$, $\Xi=g^2(\lambda+B)$ for an input clique of $g^2$ nodes with entries of magnitude below $2^B$. Write $Q=\binom g2^2$. Suppose there are $J$ pieces per rectangle of combined width at most $4\rho\lambda+c\log(2\lambda)$. Increase the absolute integer $c$ to cover all construction and entry bounds in Definition 7.

1. Enumerate $J^Q$ profiles. Every profile has the same value in its two representations. The row and column networks include the side edges. Counting both ends of each bond as in (35)–(41), the smaller total satisfies
   $$U\le N/g+Q(4\rho\lambda+c\log(2\lambda)).$$
   Keep every individual width at most $2\lambda$. Then $P=g^3\lambda$, pair load at most $P/g$, $B_1=gB+g^2(2\lambda)^c$, and the time for a network table query is $\tau=2^{c\lambda}\Xi^{O(1)}$.
2. Lemma 8(ii) searches at most $K^g$ groupings. For $\zeta=2^{-\ell-5}$, $K\mid g$ and $2\zeta^2 g\ge K\ln(2gK)$ under (40). The smaller clique has
   $$L=\left\lceil(U+2\zeta N)/K^2\right\rceil,\quad
   B'=\lceil2N/K\rceil+g^2B_1.$$
   Consequently $K^2L\le(\rho+3\zeta)N+(c/4)g^4\log(2\lambda)+K^2$. The grouping cost, the recursion, and the cost of answering its queries are together bounded per profile by
   $$K^g + T_\ell(K,L,B')\,2^{2N/K}\tau\,[g(P+B_1)]^{O(1)}.$$
3. Sum the answers and divide exactly by $d^Q$ once. A profile value is a sum over at most $2^{O(N)}$ assignments of products of $g$ tables of at most $B_1$ bits. Accumulation adds at most $\lceil Q\log J\rceil$ bits, and the divisor has $O(1+Q\log d)$ bits. These lengths are polynomial in $\Xi$. Add $\Xi^{O(1)}$ per profile for totals and accumulation, and $2^{O(\lambda)}\Xi^{O(1)}$ once for setup and finishing. Multiply the per-profile costs by $J^Q$, taking the worst child bound. Ignoring this multiplier could produce a fictitious saving.

## A schedule with two choices at the top

There is a way to avoid most of the explicit branching charge while keeping the published asymptotic exponent. Count depth $j$ **from the root of the clique recursion**. Use at most two interval groups at $j=0$, and at most $16j^2$ at $j\ge1$. Stop at the available shift count. This schedule is chosen for a simple explicit proof. The sharper $O(1/m^2)$ loss in [Frontier.md](Frontier.md) also permits linear growth with a sufficiently large constant. Pass $j$ to the recursive call. For uniform bit costs, start with $B$ enlarged by the recursion height plus one, which covers the counter throughout and only changes the outer polynomial power by a constant factor.

Write $r=1/\sqrt2$. The discrete planner has rates bounded by
$$r_0=(1+r)/2,\qquad r_j=r+1/(32j^2)\quad(j\ge1),$$
up to the same uniform additive $c\log(2\lambda)$ in width. For the latter bound use a mesh uniform in $\sqrt q$, with $m=16j^2$ steps. Each interval costs at most $\sqrt2+1/m$ before division by two. These bounds also hold if some intervals contain no shifts.

Start $K_0=2^{x_0}$ for $x_0\ge18$, $2^{x_0}\ge c+5$. Use $g_\ell=2^{3\ell+x_0}K_\ell$ and $K_{\ell+1}=g_\ell^2$. With remaining height $\ell+1$ and depth $j$, the exponent coefficients satisfy the same induction as (43)–(44), with rates indexed from the top,
$$E_{0,j}=1/2,\qquad E_{\ell+1,j}=(r_j+3\zeta_\ell) E_{\ell,j+1}+3/K_\ell.$$

For clarity, the child time bound has the form
$2^{E_{\ell,j+1} K^2L}[K(L+B')]^{C_0 K^2}$.
Use $K(L+B')\le\Xi^{c+5}$ and $J^Q\le\Xi^{cg^4/4}$. With $E\le1$, the rounded $K^2L$ and width errors cost at most $\Xi^{K^2+cg^4/4}$. The grouping search costs at most $\Xi^g$ and $c\lambda\le N/K$. Together, after factoring out the new exponential, the polynomial exponent is at most
$$cg^4/2+g+K^2+O_c(1)+(c+5)C_0K^2\le C_0g^4$$
for a large enough uniform $C_0$, as in (44). The base case enumerates at most $2^{\lambda K_0(K_0-1)/2}$ assignments.

Here is a check that the bound $E\le1$ and the needed uniformity really hold. Divide by $r^\ell$ and unroll. Each partial product of normalized multipliers is bounded by
$$\frac{r_0}{r}\exp\left(\frac{3/16+2/32}{r}\right)<1.73,$$
using $\sum_{j\ge1}1/j^2<2$ and $\sum_{\ell\ge0}\zeta_\ell=1/16$. The normalized additive terms sum to at most $\sum_{\ell\ge0}6\cdot2^\ell/K_\ell<0.01$ since $K_\ell\ge2^{18(\ell+1)}$. Thus $0.5r^\ell\le E_{\ell,j}\le0.89r^\ell$. In particular a dyadic approximation between $0.9r^\ell$ and $r^\ell$ meets Theorem D's factor-two requirement and is computable in polynomial time in $K_\ell$.

At a root of size $K_H$, the explicit profile contribution to the logarithm along a path is now
$$\sum_{j=0}^{H-1} Q_j\log J_j=O(K_H^2).$$
Indeed $Q_j\le K_{H-j}^2/4$, $K_{i+1}\ge K_i^2$, and $\log J_j=O(\log(j+2))$. The original top level alone used $\Theta(K_H^2\log(2\lambda))$ profile bits. This is an improvement to **one factor**. Wider pieces can increase the leading exponent coefficient, so this is no proof of a net speedup. Retaining the original peak width instead gives the planner experiment in the overview.

## Returning to clauses and variables

For a constant rate $\rho<1$, (40) gives $\alpha=\log_2(1/\rho)$ and $e_\ell=\Theta((\log K_\ell)^{-\alpha})$. The variable schedule above keeps $\alpha=1/2$. For $m$ clauses take the largest $K_\ell\le m^{1/9}$, so $K_\ell\ge m^{1/90}$ up to small base cases. The outside reduction uses $g=3K_\ell^8$ and Lemma 8(i). Equation (45) bounds log time by
$$2 E_{\ell,0}km+O(km/K_\ell+K_\ell^8\log K_\ell+K_\ell^2\log(km)).$$
For $n$ variables use the different cutoff $K_\ell\le n^{1/17}$ in Theorem D(a). Its counting reduction costs log time $O(k^2 E_{\ell,0} n\log(k/E_{\ell,0}))$ in its stated range. For fixed $k$, the combined result is still

$$2^{O(\min\{km/\sqrt{\log m},\,k^2 n\log\log n/\sqrt{\log n}\})}.$$

This uses the paper's reductions including Appendix D's reliance on the counting sparsification argument in Appendix C. I did not reverify that algorithm in Lean. A fixed finite piece cap at **all** levels gives $\alpha<1/2$. For Definition 7 the lower bound rules out any $\alpha>1/2$ by improving $\rho$ alone. Even a better fixed logarithmic saving in this recurrence would still leave a superpolynomial upper bound. A more powerful algorithm would need a different recurrence, a way of exploiting the restricted input tables, or a means of processing many alternatives together whose cost is not captured by enumeration and pairwise bond widths.
