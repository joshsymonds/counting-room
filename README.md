# Counting Room

How much does it cost to check that two things are equal? In one of the proofs in this repository, the answer depends on **how far apart they are**.

I'm [Josh Symonds](https://joshsymonds.com), a platform architect and product builder. I usually spend my time making large systems do more with less. Counting Room is where I get to ask the more ambitious question of what it would cost even if we designed the system perfectly.

I built Counting Room using [Orrery](https://github.com/joshsymonds/orrery) to manage agentic workflows. I put AI agents to work tracing arguments through thousands of Lean files, testing small cases in Python, and turning promising observations into proofs. Each investigation spells out what Lean checks and which arguments still need review.

Start with [Three marks and a ruler](research/ruler/index.html). Download the HTML file and open it offline. Try putting 0, 1 and 9 on an eight-hour clock, then switch to nine hours.

## Two cuts of the 3×3 grid

[Vaibhav Tulsyan's conjecture](https://hexagonmath.org/pdf/2611.00149v1#page=12) asks whether a certain grid costs at least $N^9$ to construct for every alphabet size $N$. Counting Room proves this for **$N \ge 485{,}200{,}000$ over every field**. The range $2\le N<485{,}200{,}000$ remains open here.

The idea is to split the grid in two ways. Group all summands by their cheaper cut before moving the ends of the wires. This leaves just one choice between groups to pay for, however many summands there were.

* [Read the argument and see the placements](research/tulsyan/README.md). The asymptotic lower exponent is $4+4\sqrt{2}\approx 9.657$.
* [Inspect the Lean proof](research/tulsyan/bridge/README.md). The full check constructs the Euclidean prices using OpenAI’s every-field spectral plane and proves the [rank bounds](research/tulsyan/bridge/RankBounds.lean) on Tulsyan’s original definitions.
* [Review the limits](research/tulsyan/Audit.md). The matching upper bound is a paper argument for a relaxation. The sharp network exponent is still unknown. [Upstream PR #1](https://github.com/xennygrimmato/math/pull/1) contains a lightweight version.

### The two-symbol case

For $N=2$, the conjecture asks for 512. The eighth-power bound gives 256. A separate [Lean proof of 388](research/tulsyan/binary388/README.md) works over every field without Euclidean prices. It bounds the charge in the full grid by tracking how much space the kernels of different slices have to share. Start with the [network definition](research/tulsyan/formal/Incident.lean) and [final theorem](research/tulsyan/binary388/Result.lean).

A smaller [four-wire problem](research/tulsyan/four-wire/README.md) has an exact answer. Over the two-element field, if three wires carry bits and the fourth carries one of $\ell$ symbols, the placement in the note costs $\lceil40\ell/7\rceil$ products. The note gives a paper proof and a Python checker for the constructions.

## Research guide

| Question | What you can check |
| --- | --- |
| [How does distance certify equality?](research/ruler/README.md) | An interactive example and Lean lemmas from Alpöge’s arithmetic proofs |
| [How much does a crossing cost?](research/crossing/README.md) | The earlier three-hub approach to the grid |
| [When can arithmetic rule out a coloring?](research/sat/README.md) | Lean certificates and Python tests for modular contradictions |
| [Can a cheap witness have an expensive solution set?](research/sat/rings/README.md) | A paper construction with an exponential cover cost and exhaustive checks of local tables |
| [How much polynomial degree does one extra bit cost?](research/tensor/README.md) | A finite-field argument for a restricted recovery rule and executable checks |
| [What must a language model remember?](research/inference/continuations/README.md) | A TinyLlama experiment on a finite set of prompts, including a failed transfer to a second sentence pattern |

These are selected, reproducible investigations. The SAT and tensor examples concern specific representations. Neither resolves P versus NP. The inference experiment measures predictive agreement on a limited domain. It gives no general language-model speedup.

The [reference directory](.reference/alpoge/README.md) records where to obtain the upstream proofs. Links into the downloaded Lean sources work locally after setup.

## Reproduce locally

From the repository root on x86_64 Linux with Nix flakes enabled, run

```sh
nix develop
./fetch
./check
```

The shell pins Lean 4.34.1. The fetch script verifies the archives, extracts the corpus and prepares project 11's Mathlib cache. Allow several gigabytes for the first build. Run an individual check with `./research/ruler/check`, `./research/sat/check`, `./research/crossing/check` or `./research/tulsyan/check`.

After `./fetch`, run the binary proof separately with `nix develop --command ./research/tulsyan/binary388/check`. It uses the pinned Mathlib packages and does not need the OpenAI checkout.

For a quick check, these experiments use only Python’s standard library. The [inference replay](research/inference/continuations/README.md#reproduce-on-linux-x86-64) has its own CPU and model requirements.

```sh
python3 -B -m unittest discover -s research/sat
python3 -B -m unittest discover -s research/crossing
python3 -B research/crossing/budget.py
python3 -B research/tulsyan/audit.py
python3 -B research/tulsyan/binary388/audit.py
python3 -B research/tulsyan/four-wire/verify.py
python3 -B research/sat/rings/ring_cover.py
python3 -B research/tensor/weighted.py
```

### Verify the full grid result

The default `./check` verifies the grid proof **given** the price interface. To derive those prices as well, run `./fetch` as above and add the pinned OpenAI Lean sources inside `nix develop`.

```sh
git clone --depth=1 --filter=blob:none --sparse \
  --revision=d8a83e95f2784780115951f4e26343f0de305676 \
  https://github.com/openai/math.git .reference/openai/math
git -C .reference/openai/math sparse-checkout set lean
```

Run from the repository root. The last command also checks Tulsyan’s rank objective against three hash-verified source files.

```sh
nix run .#check-bridge -- adapter  # Check the translation assuming a spectral plane
nix run .#check-bridge -- full     # Includes the spectral plane and network bounds
git clone --depth=1 --filter=blob:none --sparse \
  --revision=2eaec2cca5ba6b9456c8713db59f165b78cc72cc \
  https://github.com/xennygrimmato/math.git ../tulsyan-math
git -C ../tulsyan-math sparse-checkout set lean/EthFollowup/Barriers
nix run .#check-bridge -- full ../tulsyan-math/lean
```

The first full build can take hours. Both modes reuse upstream Lean modules under `$XDG_CACHE_HOME/counting-room` (default `~/.cache/counting-room`) and recheck local proofs on every run. The cache key includes Lean's version and the OpenAI and Mathlib revisions. Runs using the same directory take turns. For a clean build or locally edited upstream sources, set `BRIDGE_BUILD` to a fresh private directory.

### How the research runs

[Orrery](https://github.com/joshsymonds/orrery) coordinates four research programs. At a checkpoint the directors compare independent attempts, test counterexamples and decide what to try next. The [pilot configuration](pilot/default.nix) records the research questions and worker limits. The [review procedure](pilot/REVIEW.md) explains how to distinguish a paper argument, an experiment and a checked proof.

The pilot commands use private session bindings and separate research worktrees. They are unnecessary for reproduction. Building the flake and running the checks never schedule work.
