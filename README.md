# Counting Room

How much does it cost to check that two things are equal? In one of the proofs in this repository, the answer depends on **how far apart they are**.

I'm [Josh Symonds](https://joshsymonds.com), a platform architect and product builder. I usually spend my time making large systems do more with less. Counting Room is where I get to ask the more ambitious question of what it would cost even if we designed the system perfectly.

I built Counting Room using [Orrery](https://github.com/joshsymonds/orrery) to manage agentic workflows. I put AI agents to work tracing arguments through thousands of Lean files, testing small cases in Python, and turning promising observations into proofs. Each investigation spells out what Lean checks and which arguments still need review.

Start with [Three marks and a ruler](research/ruler/index.html). Download the HTML file and open it offline. Try putting 0, 1 and 9 on an eight-hour clock, then switch to nine hours.

If you're here for tensor geometry, start with [Two cuts of the 3×3 grid](research/tulsyan/README.md). Giving each wire end its own position leads to a proposed lower-bound exponent of **9.657** for the network cost. That clears the conjectured 9 for sufficiently large alphabets. The [Lean proof](research/tulsyan/Theorem.lean) assumes explicit Euclidean price rules. [PR #1](https://github.com/xennygrimmato/math/pull/1) applies it to Vaibhav Tulsyan's grid.

## Research

Each investigation keeps its notes, Lean proofs, experiments and checks together.

| Directory | Question |
| --- | --- |
| [Ruler](research/ruler/README.md) | How does an equality test become a distance in Alpöge's arithmetic proofs? |
| [SAT](research/sat/README.md) | When can modular arithmetic certify that a graph coloring is impossible? |
| [Crossing](research/crossing/README.md) | How much does it cost to move information across a grid in a counting algorithm? |
| [Tulsyan](research/tulsyan/README.md) | Can Euclidean prices push the 3×3 grid exponent past nine? |

The [reference directory](.reference/alpoge/README.md) records where to obtain the upstream proofs. Links into the downloaded Lean sources work locally after setup.

## Reproduce locally

From the repository root on x86_64 Linux with Nix flakes enabled, run

```sh
nix develop
./fetch
./check
```

The shell pins Lean 4.34.1. The fetch script verifies the archives, extracts the corpus and prepares project 11's Mathlib cache. Allow several gigabytes for the first build. Run an individual check with `./research/ruler/check`, `./research/sat/check`, `./research/crossing/check` or `./research/tulsyan/check`.

The Python experiments also run independently of Lean and the reference download.

```sh
python3 -B -m unittest discover -s research/sat
python3 -B -m unittest discover -s research/crossing
python3 -B research/crossing/budget.py
python3 -B research/tulsyan/audit.py
```

### Cached OpenAI bridge checks

The bridge is optional and currently lives in a separate worktree. The Nix command uses `research/tulsyan/bridge/check` in the current checkout first. If it is absent, the command can use a single linked Git worktree containing that checker and prints the selected path. A fresh clone needs the bridge sources before these commands will work.

In the checkout containing the bridge, run the usual `./fetch` setup. If the OpenAI reference is missing, run these commands inside `nix develop`.

```sh
git clone --depth=1 --filter=blob:none --sparse \
  --revision=d8a83e95f2784780115951f4e26343f0de305676 \
  https://github.com/openai/math.git .reference/openai/math
git -C .reference/openai/math sparse-checkout set lean
```

Run either check from the repository root. Inside `nix develop`, the equivalent commands are `check-bridge adapter` and `check-bridge full`.

```sh
nix run .#check-bridge -- adapter  # Check the translation assuming a spectral plane
nix run .#check-bridge -- full     # Also compile the proof that the plane exists
```

The first full build can take hours. Both modes reuse upstream Lean modules under `$XDG_CACHE_HOME/counting-room` (default `~/.cache/counting-room`) and recheck local proofs on every run. The cache key includes Lean's version and the OpenAI and Mathlib revisions. Runs using the same directory take turns. For a clean build or locally edited upstream sources, set `BRIDGE_BUILD` to a fresh private directory.

### Research pilot

The flake provides `pilot` in the development shell and through `nix run`. It uses the host’s Orrery CLI and the local bindings for the December pilot. Entering the shell or building the flake never schedules a job.

```sh
nix run .#pilot -- status
nix run .#pilot -- usage
nix run .#pilot -- checkpoint --dry-run
```

The [Nix configuration](pilot/default.nix) records the adopted schedules, worker limits, aims and cutoff. Every four hours the [reviewer](pilot/REVIEW.md) reads three Git journals and updates individual questions under `next/` in the review worktree. Running `checkpoint` without `--dry-run` submits changed questions as one-shot Orrery crons. It skips canceled directors, outstanding prompts and repeated dispatches in the same review period. The regular turns continue independently.

Use `cancel sat`, `cancel tensor`, `cancel tulsyan`, `cancel review` or `cancel all` after `nix run .#pilot --`. Cancellation removes recorded future prompts for the selected sessions. Running workers and builds continue. Use `usage --all` for local token totals since setup.

Keep runtime IDs outside Git and the Nix store. The private `jobs.json` under `$XDG_STATE_HOME/counting-room/pilot-20261215` (default `~/.local/state/counting-room/pilot-20261215`) maps each of the four names to its Orrery `session`, recurring `job` and Codex `thread`. The review entry also holds absolute paths to the main checkout (`root`) and the review `worktree`. The command records checkpoint receipts alongside those bindings.
