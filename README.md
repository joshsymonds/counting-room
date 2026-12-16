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
