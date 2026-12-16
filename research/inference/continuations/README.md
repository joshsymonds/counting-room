# One executable for a finite prefix and continuation family

Two histories can give nearly identical next-token predictions and
still require distinct stored states. In a trained TinyLlama model, the
distance between one pair of predictions jumps from 0.041 to 0.453
when both histories continue with *red*. The [state calculation](#a-shared-state-costs-strictly-more-including-nonlinear-machines)
tests whether a single representation can support every continuation.

The [template experiment](#follow-up-after-cross-review--smaller-tail-and-template-transfer)
also tests a compact approximation. The 18,186-byte payload matches
1,349 of 1,568 top choices on one sentence pattern. Change two fixed
words and only 452 match. These are held-out comparisons on a small
family. The payload excludes common code and does not encode the entire model.

## Reproduce on Linux x86-64

Use Python 3.11 or newer with NumPy, the
[TinyLlama 15M stories Q8_0 file](https://huggingface.co/RichardErkhov/ModelCloud_-_tinyllama-15M-stories-gguf/blob/main/tinyllama-15M-stories.Q8_0.gguf)
and the CPU libraries from [@node-llama-cpp/linux-x64 3.19.0](https://www.npmjs.com/package/@node-llama-cpp/linux-x64/v/3.19.0).
The binding checks the b9842 library hash before loading it. The model
hash is checked before inference. Run from this directory with absolute paths.

```sh
export LLAMA_BIN=/path/to/node_modules/@node-llama-cpp/linux-x64/bins/linux-x64
export TINYLLAMA_GGUF=/path/to/tinyllama-15M-stories.Q8_0.gguf
bash run.sh
```

The tests run on CPU and keep the distributions in memory.
The model and native libraries are supplied separately.

## Experiment

law.py constructs all 256 twelve-token prefixes (including BOS), followed
by zero, one or two of red and blue (IDs 2654, 7254). Fresh context per
history. A node has a 32,000-way conditional next-token law computed
from final logits by double softmax and stored in FP32. The continuations
are interventions including unlikely ones. Every node gets equal weight
within a depth. This is one sentence template and a seven-node tree.
No sampling, free generation, unseen vocabulary or length extrapolation.

## Simultaneous cut

Let H_s be the 256 × 32000 matrix of square roots of probabilities for
suffix s. Compute the Gram of [H_empty H_red … H_blue,blue] divided by
seven, without forming the concatenation. The best common rank-r left
frame maximizes its trace on the frame by the spectral theorem. This
charges the union of predictive directions across all suffixes. It leaves the
seven output readers to be paid. At rank 8 those readers alone would
take 7,168,000 FP32 bytes.

| Squared energy dropped | Individual ranks in breadth-first order | Shared rank |
|---|---|---:|
| .05 | 3 3 4 3 3 3 3 | 3 |
| .01 | 6 10 9 8 8 8 8 | 9 |
| .001 | 18 28 27 23 22 22 23 | 34 |

These are pooled tolerances on the shared side. At rank eight, root
loss rises from .005027 alone to .013549 with the common frame.
A linear recurrent state with a linear square-root readout has rank at
most the state dimension on this cut (add one for affine bias). The
converse requires compatible transitions. Squaring and normalizing,
thresholding or a nonlinear program can leave this class. For example,
equality of an m-bit prefix and suffix has an identity matrix of rank
2^m but needs just the m bits and a comparison. Rank cannot bound the
length of an arbitrary program.

## A shared transition with partial observations

closure.py splits prefixes into four folds. The random split is seeded
20261216. The harder split withholds each entire dog/cat × in/near
combination, including all its successors. The following fits use only
training rows at every depth unless explicitly marked as oracles.

1. Learn one dictionary of 128 frequent output IDs. Bundle the rest
   into one mass, with a common conditional tail. Project the square
   roots of these 129 probabilities onto 16 directions jointly across
   all training nodes, yielding rows z. Decode by squaring and normalizing,
   then expanding the tail. Evaluate full 32k TV and argmax.
2. For each internal node stack its z with the z of both successors.
   Use **one** 16-dimensional frame R (orthonormal rows) on these stacks,
   sharing across roots and both child types. State is stack times Rᵀ.
   B is the first 16 columns of R. State times B predicts current z.
   Initialize from the 93 Walsh features of the eight bits through
   degree three, retaining earlier independent columns in degree order.
3. A token t picks one affine update A_t shared across both depths.
   Let X be augmented root states, Y exact t-child states, F augmented
   states of both child types, G the t-grandchildren's current z.
   Leaves have no observed successors. Minimize
   ||X A_t − Y||² + ||F A_t B − G||². If B=U D Vᵀ then column i of
   A_t U independently regresses the stack of (Y U)_i and (G V)_i
   on the vertical stack of X and D_i F. This is a conditional least
   squares optimum for the given state and teacher-forced objective,
   with a numerical singular cutoff. Test by actually iterating twice.
   Fold B into the emission map. No extra reader per depth.

Controls use just z as state, fit updates only at the root or at both
depths, or center at each node before fitting. Ordered polynomial
distillation fits seven independent Walsh-to-z matrices with common
output. Minimum-norm fitting without degree priority is worse on blocked
folds. Cell lookup has the true 129 masses. Sparse lookup keeps the true
top 32 IDs and probabilities per history and renormalizes a common mean
on the rest. Neither lookup predicts an unobserved history.

| Method | Random TV by depth | Blocked TV by depth | Blocked top matches by depth |
|---|---|---|---|
| Training mean per node | .429 .367 .320 | .556 .449 .390 | 182 151 335 |
| Root-only update | .118 .174 .514 | .368 .286 .586 | 108 165 244 |
| All edges, z state | .118 .202 .196 | .368 .302 .266 | 108 148 505 |
| Predictive state | .125 .146 .196 | .371 .271 .262 | 108 186 574 |
| Ordered polynomial | .118 .131 .119 | .368 .266 .221 | 108 214 563 |
| Sparse lookup | .092 .115 .113 | .094 .126 .125 | 256 509 1024 |
| Cell lookup | .055 .051 .049 | .066 .063 .060 | 256 512 1024 |

Denominators 256, 512 and 1024. Predictive state reached 229, 449,
754 matches on random folds. Worst blocked TV .611. Giving it the
oracle held-out root stack changes blocked depth-two TV to .357,
so even removing prefix regression error can hurt. The pilot's rank-8
root predictor uses full output directions. Our rank-16 output cells
and transition experiment are different. Top choices alone can conceal
large distribution errors.

## Price per fitted program

Use the fixed template and eight input bits as the interface. Allow a
16-byte header for version, dimensions, depth and token IDs. The
predictive program pays 4×(93×16 + 2×17×16 + 16×129) = 16,384 bytes for
FP32 matrices plus 256 bytes for IDs and 128,000 for the FP32 tail.
Total 144,656 bytes before common code. Ordered polynomial costs
178,192 bytes with the same header, dictionary and tail. Dense FP32
lookup costs 229,376,000 payload bytes. Sparse 32 lookup costs 472,064
including its mean, cell lookup 1,052,928 including dictionary and tail,
both before header. Count source too for a standalone artifact, e.g.
`wc -c law.py closure.py run.sh` for the experiment harness with shared
Python, NumPy and teacher bindings assumed. These are array and format
budgets, not measured executable sizes.

Prefix costs 1488 signed accumulations after generating Walsh signs.
A successor reads 272 parameters, uses at most 272 MACs and carries 16
FP32 values plus depth. Emission reads 2064 parameters with that many
MACs, 129 squares and a normalization. Materializing the law reads the
tail and writes 128 kB per node. A streaming evaluator needs two state
vectors, 129 cell values and loop counters beyond parameters and output.
A static distiller recomputes the prefix projection with a different
matrix for each node. Sparse lookup also scans its mean for full output.
The experiments batch rows, fit in double, store learned matrices and
run predictions in FP32. No bit equivalence to the teacher.

Discovery enumerates 1792 teacher contexts, stores the dense table,
and forms seven 256-square double Grams at O(7·256²·32000) MACs plus
eigensolves. Training per fold scans the laws, builds a 129-square
Gram on 1344 rows, a 48-square Gram on 576 rows and solves the small
regressions, including 32 transition fits. Repeated rank checks of up
to 93 columns are for deterministic feature selection. The script also
allocates full-sized evaluation and square-root buffers. Enumeration
grows exponentially in prefix bits and continuation depth. The program
is undefined off this domain. Exact fallback would require retaining
the teacher, reconstructing the history and paying its evaluation. A
literal exception table needs history IDs and up to 128,000 bytes per
law. No general checkpoint compression follows.

## A shared state costs strictly more, including nonlinear machines

distinguish.py asks for a deterministic post-prefix state from which
the machine must supply the law after **any** of the seven continuations,
with worst-case TV ≤ ε. It cannot consult the prefix again or obtain a
private prefix-dependent correction without counting that information as
state. Unlimited computation and arbitrary nonlinear readout are allowed.
The separate control chooses its prefix encoder knowing the suffix.

For a pair of prefixes i,j let d be the maximum over continuations of
TV between their laws. If d > 2ε, merging i and j contradicts the
triangle inequality on the separating continuation. A pairwise
incompatible set is therefore a lower bound on states. Conversely for a
fixed suffix, match close pairs and send their midpoint, or cover
triples with their centroid if at every vertex the two incident distances
sum to ≤3ε. Remaining singletons get their own state. These are explicit
upper bounds. Optimal clustering is unnecessary for a strict separation.

| ε | Joint lower bound | Separate upper bounds in breadth-first order |
|---:|---:|---|
| .035 | 256 | 124 224 204 238 212 236 165 |
| .045 | 216 | 113 163 153 159 142 155 137 |
| .050 | 190 | 110 154 138 139 132 135 127 |
| .064 | 138 | 99 127 120 112 109 110 111 |
| .066 | 129 | 98 123 119 110 106 109 107 |

At .064 every separate encoder fits in seven fixed bits. A single
state needs eight. At .035 all 256 states are necessary, and retaining
the eight input bits suffices with lookup. Prefix IDs 44 and 184 have
immediate TV .040733 but .452966 after red. Merging on the current law
throws away information needed by the next update. This is a finite
example of a simultaneous cost,
proved anew using the metric. It places **no** lower bound on program
size, arithmetic, randomized hidden states or average error.

For integer checks round the normalized CDF to a grid of 2^40 and
difference. Maximum half-L1 discrepancy from stored rows 2.22e−8.
Sum absolute count differences on the top 256 coordinates and one
aggregated tail to lower-bound full L1. Refine all potentially close
pairs on the full laws. Use a margin of 2^22 counts on both sides of
the conflict threshold. The script checks the clique and disjoint
cover and explicitly decodes the .064 centroids in integer arithmetic.
A midpoint or triple centroid can use 40 fractional bits with a divisor
of two or three and a 64-bit numerator. The proof concerns the generated
dyadic table. Numerical stability of a different teacher is untested.
Tolerances were explored, not pre-registered. At .068 these greedy bounds
overlap. Discovery takes up to O(7·256²·32000) distance work plus
greedy graph search, quadratic graph space and one suffix table at a
time beyond the stored teacher. A literal separate encoder needs a
256-entry index table plus each centroid law, potentially megabytes.
This comparison isolates state cardinality at the prefix boundary.

## What the blocked fold cannot identify

The [parallel-layer argument](../../tensor/README.md) gives degree k
necessary and sufficient for its local recovery problem with one parity
selecting k parallel layers. Its upper multiplier ∏(1+x/a) erases the
selected layers. The lower witness interpolates the quadratic obstruction
and uses characteristic-two Frobenius residues in line sums over the
full incidence space. Those vanishings do not transfer. The useful
question here is whether a low-degree polynomial is *invisible* on
the observed data.

On the real sign cube, if the last two signs (x,y) never take the pair
(a,b) in training, then I=(1+ax)(1+by)/4 is exactly that missing slice.
Any function zero on training points is I times a function of the
other six signs. If the original polynomial has multilinear degree ≤3,
the other function must have degree ≤1, as its highest Walsh term
multiplied by xy cannot cancel. Conversely all seven such directions
work. Thus 86 of the 93 scalar directions are identifiable. Even exact
training recovery cannot determine the answer on this slice. One can
move a small amount of mass between two outcomes times I without
violating the probability laws.

repair.py verifies this kernel and chooses eight rows on each new
slice by taking six distinct nonconstant signs of a three-bit cube
(Walsh characters). Together with the constant their Gram is 8 Id.
Fit the residual on the eight observed rows in this seven-dimensional
space, then multiply by I. This coefficient update leaves every old
fitted value unchanged in real arithmetic. Fold into the original
93 rows before FP32 conversion. The probe design and its inverse
are paid once for all 7×16 outputs. The response coefficients are
private unless tied. No improvement in deployment size is implied.

These are **calibration results**. Added 8 × 7 teacher laws per fold.
Evaluate only the other 56 prefixes per fold, all 7 nodes. Reuse the
output frame, IDs and tail from the original 192 training prefixes.
“Refit” solves the whole polynomial problem with the same frame.

| Method | Root TV | One TV | Two TV | Two top agreement |
|---|---:|---:|---:|---:|
| No calibration | .36812 | .26597 | .22053 | .55134 |
| Offset per suffix | .29425 | .19795 | .16811 | .81362 |
| Seven directions per suffix | .28826 | .19383 | .16464 | .82924 |
| Full refit | .28819 | .19383 | .16463 | .82701 |
| Average correction across suffixes | .34148 | .20671 | .17313 | .80357 |
| Reuse root correction | .28826 | .28240 | .25888 | .57254 |
| Random eight, seven directions | .29408 | .20540 | .17542 | .79199 |
| Random eight, refit | .30097 | .21494 | .18654 | .77121 |

Random uses eight seeded trials per fold with their own complements.
The offset captures most of the gain. The full-rank designed update
takes at most 7×8×112 signed accumulations after predicting the probes,
then 7×4×112 scaled adds for the sparse lift (each selector term has
four Walsh coefficients), versus a new 200×93 least-squares solve.
An explicit unfused correction costs 7×112 FP32 coefficients plus a
slice ID, versus just 112 for the offset. Fusing keeps the static
distiller's price. The same selected rows need not identify coefficients
on a different template or higher-degree law. No unseen-slice claim.

## Testing the alternative · exact state, approximate readout

sparse.py keeps the eight prefix bits and a three-bit node number.
The root is 0. On suffix bit t the new node is 2j+1+t. This one integer
update is exact through the supported depth. It rejects a third token
or another token ID. The compiler consumes the eight bits directly,
with no tokenizer in its price. It emits a byte string and the reader
decodes that string for every measurement. The frame of output cells,
selected IDs and tail are learned anew in each fold. Tail probabilities
use one byte per vocabulary entry, zero for omitted entries and otherwise
rounded log₂ probabilities at step 1/8 clipped to codes 1–255.
Renormalize after decoding.

Compare three orthogonal frames for the seven suffixes. The first
assigns a private map to every node. The second takes Walsh contrasts
within each depth. The third additionally mixes the three level means
into a shared DC term and two contrasts. Under each choice, fit 123
terms from 7×93 candidates by greedily selecting the largest remaining
squared correlation of a 16-vector and refitting that channel by least
squares. No evaluation rows in the fit. Each term pays two bytes for
its indices and 64 for coefficients. The header is 16 bytes, the
dictionary 256, the tail 32,000, emission 8256. Total **48,646 bytes**.
Using 123 terms requires at most 1968 coefficient MACs after Walsh
signs and basis lookup, then 2064 emission MACs. The code computes all
terms even for zero weights. A streamed evaluator can hold 93 signs,
16 accumulators and the 129 cells plus scalars and a small fixed basis.
The Python test batches examples. The 123 residual scans and small
least squares solves are offline. Givens updates might help discovery
but are untested.

A stronger static control pays for all 651 private terms in int8
with one FP16 scale per row, including the 16 emission rows. It solves
the ordered polynomial model, rounds to nearest with clipping, and
reads the coefficients back into FP32. Total **46,086 bytes** including
12,480 int8 coefficients and 1334 scale bytes. Only the current node
needs 93×16 signed accumulations and the same output dimensions, plus
dequantization. The test reconstructs the entire array. Both models
pay for reading and decoding the 32,000 tail bytes (or an expanded
128 kB resident table) and materializing 128 kB per law. These prices
exclude the fixed reader code. The full sparse.py including discovery
and comparison is 6254 source bytes, plus the Walsh design routine and
shared Python/NumPy environment. The teacher remains a discovery cost.

| Split | Compiled reader | TV by depth | Top matches, all depths | Worst TV |
|---|---|---|---:|---:|
| Random | Private | .127 .140 .129 | 1544 / 1792 | .263 |
| Random | Shared | .125 .136 .124 | 1585 / 1792 | .264 |
| Random | Dense int8 | .118 .131 .120 | 1615 / 1792 | .251 |
| Blocked | Private | .429 .311 .251 | 704 / 1792 | .691 |
| Blocked | Shared | .411 .291 .244 | 834 / 1792 | .691 |
| Blocked | Dense int8 | .368 .267 .221 | 891 / 1792 | .609 |
| Calibrated | Private | .162 .172 .158 | 1298 / 1568 | .279 |
| Calibrated | Shared | .160 .170 .154 | 1329 / 1568 | .281 |
| Calibrated | Dense int8 | .154 .164 .148 | 1349 / 1568 | .271 |

Calibrated adds the same eight designed prefixes and their continuation
laws to training, including for the output dictionary. Seven of 1568
calibrated int8 predictions exceeded TV .25, versus 843 of 1792 blocked.
Even a hypothetical precomputed dense exception table would cost
128,000 bytes per such law plus indices. There is no online error
detector here. The actual program returns an approximation throughout
its domain. Sharing helped against the sparse control but lost on
both size and mean TV against this simple quantized distiller. No
compression ratio against a general-purpose transformer is meaningful
on this restricted input domain.

## Follow-up after cross-review · smaller tail and template transfer

The second stage of `run.sh` runs [tail.py](tail.py).

Keep the original int8 calibration folds. Replace the 32,000-byte
tail with a four-byte format and size tag, followed by either 2m
equal-mass midpoint quantile IDs or m pairs of ID and FP16 probability
for the largest tail entries with the remaining mass spread uniformly.
Both use 4m bytes. tail.py serializes, removes the original dense tail
and decodes the shorter payload. A tail fit sorts 32k weights or forms
a CDF and does binary searches. Evaluation uses O(m) entries plus the
fixed output cells, and O(32000) writes for a full probability vector.
The script expands tails in double, using another 256 kB transient
before batching the laws. Quantiles may give zero mass to unseen tokens,
so a good TV score need not bound log loss.

| Tail | Bytes | Original mean TV | Changed mean TV |
|---|---:|---:|---:|
| Log grid | 46086 | .15371 | .61816 |
| 2048 quantile IDs | 18186 | .16118 | .62219 |
| Top 256 | 15114 | .16948 | .62716 |
| Top 1024 | 18186 | .15667 | .61976 |
| Top 4096 | 30474 | .15388 | .61825 |
| Top 1024 plus template calibration | 18634 | .15667 | .50129 |

The defeat changes the article immediately before the color from “a”
to “the” and the final “the” to “her”. Both twelve-token forms share
the original eight input bits. The first five programs see no template
bit. Across the paired 1568 evaluation histories, the two teacher laws
are .60695 TV apart on average. Triangle inequality therefore forces
at least .30348 average TV on the equally weighted mixture for **any**
predictor blind to the template (rounded). The 18,186-byte program
kept 1349/1568 top choices on the original vs 452/1568 changed.

In the last row supply one more input bit, charge 448 bytes for seven
16-coordinate FP32 offsets, and observe eight **new** prefix trees
(56 laws, all with dog/in, disjoint from test). Average residuals in
the old output frame. Inference reads one extra offset and adds 16
numbers on the new template. This raised the changed top count to
820/1568, worst TV .90207. Every original output is unchanged. A single
template bit resolves the interface ambiguity, but the fitted offset
does not recover the trained law. These are two variants of one sentence.
No general compression claim or evaluated standalone tokenizer.
