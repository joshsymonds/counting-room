# One parity can require linear degree in the field size

How expensive is it to recover a difference of two table entries from
measurements on lines? The answer depends on which parallel layers a
single parity bit selects. This is a paper proof with finite tests.

## The measurements

Put a binary variable on every point. Each line reads the parity of its
variables. The column $c_j$ records which line parities change when bit
$j$ flips. The **star** consists of the lines through the origin. Our
table $F$ takes the star readings and one extra parity $u$ as its input.
Flipping the center changes every star bit and leaves $u$ alone.
Flipping a different point changes just one star bit, and may change $u$.
Denote this change of input by $w_j$.

The observations at $j$ are the sums $F(z)+F(z+w_j)$ for every input $z$,
over a field of characteristic two. Each pair can be shifted by an arbitrary
common value without changing those observations. Hence a linear functional
is recoverable precisely when its coefficients agree on each pair.
The target at the center is $F(0,0)+F(\mathbf1,0)$.

## Recovery model

Use the full point set in five dimensions over $\mathbb F_q$, $q=2^t\ge64$. Write points as $j=(x,y)$, center zero. Let $1\le k\le q/16-1$ and take any set $S$ of $k$ nonzero field elements. The extra bit has value $[x\in S]$ on $c_j$. It is a binary sum of line rows by partitioning each selected hyperplane into parallel lines. The scalar table depends arbitrarily on the whole star and this bit. No affine addition is needed for the obstruction.

Let $V_D$ be the span over a common extension of the products of line indicators with arbitrary polynomials of total degree at most $D$ on point coordinates. A rule assigns to each point $j$ a linear functional $h_j$ of the scalar table. For each table input $z$ the vector $j\mapsto h_j(z)$ of **coefficients** must belong to $V_D$. Equivalently apply one linear map to the columns $c_j$ tensored with the vector of all monomials through degree $D$ evaluated at $j$. This allows summing any number of polynomially weighted incidence rules before imposing recoverability.

For $j\ne0$ require recoverability from all translated differences in its own measured step $w_j$, or equivalently invariance of the coefficient vector under $w_j$. At zero require the complement difference from the zero word. All table inputs are attainable since each transverse direction realizes both extra-bit values and horizontal directions give pure star bits.

**The minimum degree is exactly $k$.** Necessity also holds for any linear combination of translated complement differences whose weights sum to one. This is a local statement with unlimited shifts. It has no list-size or mean-rank conclusion.

## Construction at degree k

Set $E(x)=\prod_{a\in S}(1+x/a)$. Order all star bits. For each bit take the difference across its edge in the path from zero to the all-ones word in this order, keeping the extra bit zero. Multiply this functional by the indicator of the corresponding line through zero and by $E(x)$, then sum over bits. At zero the path telescopes. Off center either the multiplier is zero or the one contributing edge is available in the measured step. This proves sufficiency.

## A dual witness below degree k

Put $M=q/8$ and use the transverse slopes $d\in\mathbb F_q^4$. Define
$$
 B(d)=\prod_{l=1}^4d_l^{M-1},\qquad C(d)=\prod_{l=1}^4d_l^{q-M},
 \qquad K_{de}=B(d)C(e)+C(d)B(e).
$$
Both functions sum to zero over slopes by the field power sums, and their pointwise product sums to one since each exponent in the product is $q-1$. Hence every row of $K$ sums to zero, its diagonal vanishes, and $Q(v)=\sum_{d<e}K_{de}v_dv_e$ has $Q(\mathbf1)=1$. In particular $Q(v+\mathbf1)+Q(v)=1$ at **every** word. Ignore horizontal bits throughout the witness.

Take the polynomial
$$
 A(x)=\prod_{b\in\mathbb F_q^*\setminus S}(1+x/b).
$$
It equals one at zero and vanishes off $S\cup\{0\}$. For $a\in S$ let $L_a$ be the degree $k-1$ Lagrange basis polynomial on $S$ with $L_a(b)=[a=b]$. Define a function on table inputs $(v,u)$ at each point by
$$
 Y_{x,y}(v,u)=A(x)Q(v)+u\sum_d v_d\sum_{a\in S}A(a)L_a(x)
               K_{d,\,(y+(x+a)d)/a}.
$$

**Invariance.** At $x=0$ the second term is zero by the diagonal of $K$. Off center in this layer only a horizontal bit flips. At the center the complement changes the value by one at any input. For $x\ne0$ put $e=y/x$. The coefficient of $uv_e$ is zero because the second index for $d=e$ is always $e$. When $x\notin S$ only $v_e$ flips and $A(x)=0$. When $x\in S$ the only surviving interpolation term has $a=x$. Changing $u$ adds $A(x)\sum_d v_dK_{de}$, exactly the change in the quadratic part when $v_e$ flips.

**Orthogonality.** Fix $(v,u)$. Sum $Y$ on an arbitrary affine line after multiplying by any polynomial of degree at most $k-1$. The first term vanishes because its degree on the line is at most $(q-1-k)+(k-1)=q-2$. In each remaining summand the multiplier and interpolation polynomial together have degree at most $2k-2\le M-4$. The second index of $K$ is affine in the line parameter. For $B$ the resulting total degree is at most $4(M-1)+M-4<q-1$. For $C$ all exponents before multiplication are multiples of $M$ by Frobenius. After multiplication each has residue at most $M-4$ modulo $M$ and is below $4(q-1)$. The only possible positive multiples of $q-1$ in that range have residues $M-1,M-2,M-3$. Thus no such power occurs. Constants also sum to zero in characteristic two.

Consequently every coordinate of $Y$ annihilates $V_{k-1}$. Summing the bilinear products $\langle Y_j,h_j\rangle$ over points gives zero by this orthogonality. Each off-center product vanishes separately by pairing along its nonzero step. The center gives one, a contradiction.

The same argument tolerates omitting points covered by $r$ affine hyperplanes missing the center when $D+r<k$. Multiply $Y$ by a product of their defining affine equations normalized to one at zero. This preserves invariance and makes every omitted term zero. On general dense subsets there is no guarantee of such a cover.

## Checks and interpretation

Run `nice -n 19 python3 -B research/tensor/weighted.py`. The [test](weighted.py) checks the formal exponent exclusions, the factorized slope sums, and the first nonzero moment of $A$ at degree $k$. It tests actual line restrictions against every parameter monomial through $k-1$ and tests both table layers with seeded sparse words at $q=64,128$ and $k=3,7$. These are finite checks of the paper argument.

A different choice of representatives, different test spaces, or identities coupling labels need not satisfy the recovery hypothesis. Even the degree-$k$ rule above supplies neither a large simultaneous certificate basis nor common shifts that keep the extra bit fixed. No low-price predictor, frame bound or Boolean circuit lower bound follows.
