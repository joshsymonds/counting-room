# Three marks and a ruler

**Start with [Three marks and a ruler](index.html)**. Open the file in a browser. It works offline. Try the 8-hour and 9-hour clocks.

[The crossing tensor and SAT](../crossing/README.md) follows the same four-corner test into the counting algorithm, with exact integer experiments, Lean checks and a proposed bound for whole grids.

Levent Alpöge [wrote on December 7](https://x.com/__alpoge__/status/2130080183470411888) that finding “the right definition” felt like “finally being able to meet the integers for the first time.” [An accessible transcription](https://www.alphaxiv.org/abs/2612.abc-vojta-announced-results) preserves the context. He listed several results without identifying the definition. In [a later reply](https://x.com/__alpoge__/status/2132615618272886987) he explicitly mentioned the relevance of the Euclidean geometry paper.

My best reading is that **one can measure how much information an arithmetic pattern has to preserve, both overall and as seen by each prime, and use geometry to constrain all those measurements together**. This is an interpretation of the December source. I cannot identify a unique declaration as the authors' moment of discovery.

## How the two examples connect

Take three marks at 0, 1 and 9. Their gaps give 1 + 8 = 9. Addition tells us where the marks sit. Factoring tells us which marks coincide on clocks of size 2, 4, 8, 3, 9 and so on. A high power of a prime means a coincidence persists as you enlarge that clock. This part is elementary.

What the authors build is a way of measuring *whole systems* of constraints. A table can record a rule like “the two cards must agree.” A table with many inputs is called a tensor here. Put its inputs at points. A score for matching two cards with two possible faces, in suitable units, gives the distance between the points. Now two independent matches along the diagonals of a square have a greater total length than either pairing along opposite sides. The proof has to make this distinction survive sophisticated ways of combining simpler tables and allowing errors.

There is a second step. The authors build measurements for a system of integer linear combinations, first globally and then for each prime. The local measurements can fall short. **Their shortfalls have to fit a common bound.** For an admissible system with just the addition row [1, 1], an upper bound on the combined weighted shortfall is one bit. This concerns the authors' scores. It says nothing about how many bits disappear when you add two ordinary computer integers. The proof later gets an even stronger equality in a special setting.

For a familiar comparison, multiplying by 8 hides all distinctions on an eight-hour clock. On a nine-hour clock it is reversible. The authors' general accounting reproduces the familiar three factors of 2 in 8 when applied to scaling a full unit of dimension. The actual advance is being able to account for more complicated systems while respecting their shared constraints.

For abc, a hypothetical sufficiently large counterexample would have too much repeated prime divisibility. The proof turns that into conditions on polynomials. In the final contradiction, it gets a prime that divides neither b nor c, while forcing a power of their product to vanish modulo that prime. This is impossible. The difficult part is getting both facts for **the same prime**.

## Source trail

All paths below are relative to [project 11](../../.reference/alpoge/Arithmetic/project-11/src/). The names in the left column are my descriptions. The code in the archives has been left unchanged.

| What to look at | Where to read |
| --- | --- |
| The matching table and the four-corner test | [M64375](../../.reference/alpoge/Arithmetic/project-11/src/P/M64375.lean) lines 33, 88–132 and [M32970](../../.reference/alpoge/Arithmetic/project-11/src/P/M32970.lean) lines 11–30. The test is 1 precisely when corners 0 and 2 agree, and 1 and 3 agree. The lower bound concerns sums of signed four-cycle contractions with dyadic scaling, modulo integer errors, for arbitrarily large input sizes. |
| Why the matching rule is a ruler | [M00506](../../.reference/alpoge/Arithmetic/project-11/src/P/M00506.lean) lines 213–216, [M82827](../../.reference/alpoge/Arithmetic/project-11/src/P/M82827.lean) lines 13–16. For n choices the value is distance times ln n. Divide by ln 2 for bit units. The distance on a Flat is Euclidean. |
| From the four-corner theorem to the plane | [M91195](../../.reference/alpoge/Arithmetic/project-11/src/P/M91195.lean) proves w026558. [M84683](../../.reference/alpoge/Arithmetic/project-11/src/P/M84683.lean) line 53 gives the strict four-point inequality defined in M64375 line 150. [M16933](../../.reference/alpoge/Arithmetic/project-11/src/P/M16933.lean) line 14 gives a Flat. [M19771](../../.reference/alpoge/Arithmetic/project-11/src/P/M19771.lean) and [M59042](../../.reference/alpoge/Arithmetic/project-11/src/P/M59042.lean) obtain the stronger package w039973 including its Liouville property. |
| Where all the primes enter | [M64137](../../.reference/alpoge/Arithmetic/project-11/src/P/M64137.lean) lines 100–110, 138–146 and 173–181. For every finite set of primes, the sum of log(p) × (global score J − local score Δp) is bounded by a weighted log-size and entropy expression, up to arbitrary positive error. Each difference is nonnegative. [M78255](../../.reference/alpoge/Arithmetic/project-11/src/P/M78255.lean) lines 107–111 give the binary entropy bound. See also [M11166](../../.reference/alpoge/Arithmetic/project-11/src/P/M11166.lean) lines 186–201 and 244 onward. |
| Evidence these measurements exist | [M27339](../../.reference/alpoge/Arithmetic/project-11/src/P/M27339.lean) and [M14770](../../.reference/alpoge/Arithmetic/project-11/src/P/M14770.lean) produce the structure in [M17294](../../.reference/alpoge/Arithmetic/project-11/src/P/M17294.lean) lines 50–65. [M27266](../../.reference/alpoge/Arithmetic/project-11/src/P/M27266.lean) lines 36–68 and [M55384](../../.reference/alpoge/Arithmetic/project-11/src/P/M55384.lean) build the objects used in [M35315](../../.reference/alpoge/Arithmetic/project-11/src/P/M35315.lean) lines 13–15 and 35–36. |
| A second, concrete measure of local discrepancy | [M32461](../../.reference/alpoge/Arithmetic/project-11/src/P/M32461.lean) lines 26–69 and [M33392](../../.reference/alpoge/Arithmetic/project-11/src/P/M33392.lean) lines 28–58 compare taking a matrix image before and after passing to a prime. [M50779](../../.reference/alpoge/Arithmetic/project-11/src/P/M50779.lean) lines 130–131 and 185–195 show scaling by q adds the prime exponent times image dimension locally and ln(abs(q)) times dimension in total. This is a different formula from the one-bit bound. |
| From the geometry to an auxiliary prime | [M35315](../../.reference/alpoge/Arithmetic/project-11/src/P/M35315.lean) supplies w177196 to [M95433](../../.reference/alpoge/Arithmetic/project-11/src/P/M95433.lean) lines 17–27 via [M12451](../../.reference/alpoge/Arithmetic/project-11/src/P/M12451.lean). The result specializes the vanishing principle v285448 in [M56484](../../.reference/alpoge/Arithmetic/project-11/src/P/M56484.lean) lines 82–101. [M36453](../../.reference/alpoge/Arithmetic/project-11/src/P/M36453.lean) lines 26–89 define the weighted polynomials and Witt coordinates. Many intermediate estimates are omitted here. |
| Why abc follows | [M41697](../../.reference/alpoge/Arithmetic/project-11/src/P/M41697.lean) lines 18–25, 83–108 encode a, b, a+b, prime-power factors, and the test polynomial. [M03901](../../.reference/alpoge/Arithmetic/project-11/src/P/M03901.lean) lines 62–83 force the contradiction. [M38351](../../.reference/alpoge/Arithmetic/project-11/src/P/M38351.lean) selects parameters. [M86911](../../.reference/alpoge/Arithmetic/project-11/src/P/M86911.lean) converts the large-case bound. [M51623](../../.reference/alpoge/Arithmetic/project-11/src/P/M51623.lean) and [the final wrapper](../../.reference/alpoge/Arithmetic/project-11/src/Statements/AbcInequalityRationalsProved.lean) connect to the [published statement](../../.reference/alpoge/Arithmetic/project-11/src/Statements/AbcInequalityRationals.lean). |

For comparison, the separate [Arithmetic tensor geometry manuscript](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) gives a readable picture of matching indices. Its notation, normalization and arguments belong to that work. The source trail above comes from Alpöge's release.

## Reproduce locally

Run these commands from the repository root. The Nix shell pins the upstream Lean 4.34.1 binary for x86_64 Linux, adjusts its loader for NixOS, and uses the Nix compiler for new executables. Mathlib is pinned by the release to d13f23b7. No global Lean installation is needed.

```sh
nix develop
./fetch
./research/ruler/check  # selected upstream modules and Ruler.lean
python3 research/ruler/trace.py
python3 research/ruler/trace.py project-11 Statements.AbcInequalityRationalsProved P.M35315 P.M00506
```

[MIT's archive index](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) supplies the 14 archives and [SHA-256 list](../../.reference/alpoge/archives/tarballs.sha256). All matched here. The scripts use the pinned HTTPS URLs and ignore global Git URL rewrites for these commands. The extracted sources and build products are untracked. Fetch skips extraction if Arithmetic already exists. Search them with `rg --no-ignore 'w026558' .reference/alpoge/Arithmetic/project-11/src`.

**Scope of verification.** [Ruler.lean](Ruler.lean) checks the two sample patterns, clock examples, the conditional ruler formula and the one-bit consequence of the model assumptions. Both named lemmas report only propext, Classical.choice and Quot.sound. Neither proves existence of the model. The full abc proof was read selectively, not rebuilt here. [Andrew Sutherland's verification report](https://math.mit.edu/~drew/alpoge-anon-claude/) covers the 41 published statements and describes checker limits.

The static import scan finds 2,511 local files reachable from rational abc, including the entry file. All 56 proof entry files across 15 projects transitively import the nine selected module names. Some statements have multiple parts. Imports establish availability, not use by individual proofs. The explicit calls in M35315 and M95433 are much stronger evidence for the abc case.

## Open questions

A good next investigation would unpack one bound between the construction in M35315 and the vanishing principle in M56484. A readable tour of this path looks like days of work. A checked reconstruction of all the intermediate estimates could take weeks or longer. The main uncertainty is how much background theory needs to be explained.

On publication, Alpöge's [December 14 reply](https://x.com/__alpoge__/status/2132615618272886987) describes automated replacement to make the files shareable quickly after approval and an earlier hold. It leaves the reason for that hold unclear. The [December 5 cryptography statement](https://www.anthropic.com/news/joint-statement-cryptography) reports restrictions on cryptographic findings and does not identify this work. I found no direct evidence tying the two together.
