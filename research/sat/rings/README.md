# An exponential binary cover after imposing every wire

This paper argument and [exhaustive checks](ring_cover.py) concern a
particular way to describe **all** solutions of a Boolean network.
Finding one solution can be much cheaper.

For each k at least one there is a strongly connected ring of 2k
pentagons with six to the k fixed points. The **exact** number of
binary-clause pieces required to cover this solution set is $2^k$,
even fractionally. One model is easy to read off, and the whole
relation has a linear-size factored representation. On the same
one-export class with every source negative, two pieces suffice.

## Model being charged

Each piece is the projection onto the original physical bits of a
conjunction of clauses of length at most two with arbitrary auxiliaries.
Every projected word must solve the original network. Require coverage
of each physical fixed point by at least one piece, or total weight at
least one for nonnegative fractional covers. Every piece is closed
under componentwise majority. Take three satisfying lifts and apply
majority. If a binary clause fails, two of the three rows falsify each
literal, so at least one row falsifies both. Projection commutes with
majority. Conversely a finite majority-closed relation is binary
definable by forbidding absent unary and binary projections. To see
sufficiency, match a candidate on any subset of coordinates by
induction on its size. For size at least three, omit each of three
different coordinates in turn and take the majority of the resulting
three witnesses. Empty relations use an empty clause.

## A ten-bit example that repeats independently

Encode raw bits as numbers with slot zero least significant. The
sign mask c gives signed inputs $y=x\oplus c$. Let edge i carry
$y_i y_{i+1}$ cyclically. In a routing p, export edge p[0] to slot
zero of the **next** cell, and send p[i] to slot i locally for i>0.
Alternate these two types in order around a ring.

| Cell | p | c | Rows encoded as raw word plus 32 times export |
|---|---|---:|---|
| A | 4,2,3,1,0 | 15 | 9, 3, 2, 56, 52 |
| B | 2,4,3,1,0 | 31 | 24, 9, 6, 5 |

The four internal equalities give these rows by checking 32 words.
Every pair of neighbors in a pentagon has a common destination, so
all belong to one weak component. Exports connect the ring. Two reads
and two inputs per vertex give balance, hence strong connectivity.
No edge targets either endpoint and every edge is used once.

B exports zero on every row, so every A has input zero. The raw
(A,B) pairs have exactly these possibilities, with the first row
for middle wire zero and the second for one.

    (2,24), (2,6)
    (24,9), (24,5), (20,9), (20,5)

There are no further interactions among pairs. The physical solution
set is the direct product of this six-word relation over k pairs.
Fixing the k middle wires leaves a product of sets of size at most
two on each cell, so each of the $2^k$ assignments gives one binary
piece. A witness for any k is the repetition of (2,24).

For the lower bound take the four pair words with B equal to 24,
6 or 9. Any three have an invalid majority. If both middle-zero
words occur then the B majority of 24,6,9 is 8, which is missing.
Otherwise the A majority of 2,24,20 is zero, also missing.
Consequently any sound piece meets at most two of the four choices
in each pair projection. Even correlated pieces cover at most
$2^k$ of the $4^k$ distinguished solutions. Multiplying by fractional
weights and summing gives the matching lower bound.

## What the signs and the representation change

With all signs negative an input zero at slot zero forces export zero
in any one-export cell. The finite check tries the 19 possible
routings after rotating the incoming slot to zero. Thus the boundary
bit cannot increase around the ring and must be constant. For every
choice of input and export, the local physical relation is majority
closed. The script checks this last fact even for all 32 sign words.
Fix the common boundary bit either way and conjoin the local binary
descriptions. Thus two pieces suffice throughout this all-negative
one-export class. The example uses one positive source per ten bits.

Run `python3 -B ring_cover.py` in this directory. It checks all 2,432 pinned tables,
the four forbidden majorities and the exact six local solutions.
It compares the product with direct physical enumeration at k=1,2.
A solver can instead compose the two-bit
boundary relations and store local lifts, using linear word time.
This bypasses the lower bound by projecting away private bits and
choosing a lift only after finding a boundary solution. In the example
even *all* lifts fit in a product of tiny tables. Thus a compulsory
union of binary descriptions on physical variables can be exponentially
costlier than this schedule. The argument does not charge a solver
that only finds a witness, discards solutions during simplification,
uses a nonlinear decoder or proves emptiness.
