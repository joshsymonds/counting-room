# An exact cost for four equality wires over $\mathbb F_2$

Suppose three equality tests compare bits and a fourth compares letters from an alphabet of size $\ell$. In the placement below, the minimum number of row and column products needed to compute all four tests jointly is

$$
6\ell - \left\lfloor 2\ell/7 \right\rfloor = \left\lceil 40\ell/7 \right\rceil.
$$

A single letter costs six products. Four letters together cost 23, and seven cost 40. Combining these three building blocks attains the lower bound for every positive integer $\ell$.

This is a paper proof with [executable certificates](verify.py) for the upper bounds. Only the fourth alphabet varies. All arithmetic is over the two-element field. The full [3×3 grid](../README.md) has 18 wires and a different cost question.

## What must be built

Compute the product `[x=X][i=j][u=U][w=V]` of four equality indicators over F₂ by adding paid products modulo two. A paid row is a product of three functions on (x,i,u), (w,j,X,U), V. A paid column is a product on (x,w,j), (V,i,u), (X,U). Only w,V take ℓ values, all other variables are bits. Below [a,b] means the binary determinant of two vectors of length two. Take the standard basis e₀,e₁ and evaluate at $a=e_x$, $b=e_{1-X}$, so $[a,b]=[x=X]$. Treat (V,i,u) as a basis input and (w,j,U) as an output coordinate. The objective is the identity between them times [a,b].

## Six leading blocks and one shared block

In the binary plane let d range over its three nonzero vectors. For the other two vectors p,q in increasing bit order put P_d(v)=[p,v]q. This projection kills p and fixes q. Hence [v,P_d(v)] is one precisely at v=d. Here each of three maps handles two directions without an extra correction.

Index the leading six blocks by r=(z,d) with z=0,1. Write the input there as L(Cᵣ) with rows Cᵣ(e₁), Cᵣ(e₀), where Cᵣ is an arbitrary linear map on the plane. Write the last input as T in the tensor square of the plane. The two rows per leading block emit the two components of Cᵣ(a). The output for an emitted vector v goes to b⊗v in block r and to

    Gᵣ(b,v) = e_z ⊗ [d,b] P_d(v)

in the last block. Each component uses a fixed V indicator. The other two factors use precisely the two remaining row tables. By a⊗C(b)+b⊗C(a)=[a,b]L(C), the remaining response on this input is

    leading r      a⊗Cᵣ(b)
    last           [a,b]T + Σᵣ Gᵣ(b,Cᵣ(a)).

It suffices to give 28 basis inputs each with a single separated response. The dual basis supplies the (V,i,u) column factors.

## Construct the basis by a common correction

Change only the description of the input basis, keeping the paid rows fixed. Let

    Y = T + Σᵣ e_z ⊗ P_d(Cᵣ(d)).

This is an invertible triangular change and need not be implemented by an extra table. The first 24 inputs have Y=0, one nonzero Cᵣ(a)=φ(a)v, with φ a coordinate form and v either p or q. For each r these four maps are a basis. If P_d(v)=λv, the last response is e_z⊗λ[d,a]Cᵣ(b), by [a,b]φ(d)+[d,b]φ(a)=[d,a]φ(b). It has the same right factor as the leading response.

For the last four inputs take Y=e_z⊗y with y a unit vector. In the three blocks for this z take Cᵣ(a)=[d,y]a. Set all other Cᵣ to zero. These inputs complete the basis. For fixed b the linear operator

    H_b(a) = Σ_d [d,y][d,b]P_d(a) + [a,b]y

preserves every line. Indeed [a,H_b(a)]=[a,y][a,b]+[a,b][a,y]=0 by the indicator property. Such an operator is scalar, say H_b(a)=λ(b)a, with λ linear. To see the actual last response, note that Σ_d [d,y]P_d(d)=λ(e₀)e₁+λ(e₁)e₀, by adding H_e₀(e₁) and H_e₁(e₀). Consequently the last response equals

    e_z ⊗ (λ(b)a + [a,b] · (λ(e₀)e₁+λ(e₁)e₀)) = e_z ⊗ λ(a)b.

All leading blocks also have right factor b. This gives four more separated columns. The construction relies on the three binary directions. Merely counting what each projection can do alone would miss the cancellation.

## Lower bound by squaring the second argument

Write r for the row count and c for the column count. Put n=4ℓ and S=r+c. Use generic argument vectors a,b over the rational function field. The identity on the four pairs of basis vectors extends by bilinearity. Write the column map as D(a,b)=Σ(Aᵢ(a)⊗Cᵢ(b))Bᵢ and the row map as W_b R_a. The letter C here denotes column factors, independent of the leading input coordinates above. Here Bᵢ is the linear functional on inputs from the middle column table. The other column tables give the linear pencils Aᵢ(a) and Cᵢ(b). The r row products factor through r scalar signals via R_a followed by W_b. Thus D(a,b)+W_b R_a=[a,b]I. Allow the two outer row factors to merge for this lower bound. If H is the kernel of the stacked B and h=dim H, the unevaluated row pencils contain every linear form in b times H by varying a on H. Evaluation loses at least h dimensions, so rank W_b≤r−h.

Discard zero products. For generic a write q=dim span Aᵢ(a), p₀=dim span Aᵢ(a)⊗Cᵢ(a). At the diagonal D(a,a)=W_a R_a, and forming D from the product list can lose at most c−n+h dimensions. Thus p₀≤S−n. At b=a squared coordinatewise the determinant is generically nonzero, so the corresponding product span has dimension p≥n−r+h≥2n−S. Also p≤2q.

Choose q first vectors as basis, express the others with coefficients zᵢⱼ, and quotient each basis block by its own second vector using determinant. The residual matrix has entries zᵢⱼΔᵢⱼ where Δᵢⱼ=[Cᵢ(a),Cⱼ(a)]. Its rank is p₀−q. At b the residual entries become zᵢⱼΔᵢⱼ² since the tables are binary. The entrywise multiplier Δ has rank at most two because each determinant is a difference of two coordinate products. Each rank-one summand only rescales rows and columns. Hence p≤2p₀−q. Combining p≤min(2q,2p₀−q)≤4p₀/3 gives 7S≥10n. The generic test uses indeterminates, not a claim about evaluating just the binary directions.

## Composition and checks

A single symbol costs six via `[x=X][i=j]=(i+x)(j+X)+[x=j][i=X]`, multiplied by `[u=U]`. Expand the u match for two rows, and both u and i matches for four columns. Partition ℓ=7k+s into k seven-symbol blocks, one four-symbol block if s≥4, then singleton blocks. Extend both sides of the w,V match by zero on the other blocks. Every term contains both ends in their permitted tables. Cost is 40k+6s−[s≥4], exactly the lower bound. No additivity assumption is needed.

Run the following from the repository root with Python 3.

```sh
python3 -B research/tulsyan/four-wire/verify.py
```

Each triple of integers in [the checker](verify.py) is a product of three local tables stored as bit masks. The lowest bit is address zero. For an alphabet of size $\ell$ the addresses in table order are

| Orientation | First table | Second table | Third table |
|---|---|---|---|
| Row | $4x+2i+u$ | $8w+4j+2X+U$ | $V$ |
| Column | $2\ell x+2w+j$ | $4V+2i+u$ | $2X+U$ |

The function `four()` gives the 23 products explicitly. The function `seven()` recovers the 28 column input forms from the basis above by binary elimination. The checker expands all products at their original addresses and compares the full matrix with the identity. It also checks that the listed product tensors are independent. Independence alone would not prove optimality among all possible lists.

| Letters | Rows | Columns | Assignments checked | Matching assignments |
|---:|---:|---:|---:|---:|
| 1 | 2 | 4 | 64 | 8 |
| 4 | 7 | 16 | 1,024 | 32 |
| 7 | 12 | 28 | 3,136 | 56 |
| 12 = 7 + 4 + 1 | 21 | 48 | 9,216 | 96 |

The mixed case checks every off-block zero as well as the three diagonal blocks.
