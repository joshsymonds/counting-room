# Counting Room

Counting Room explores how arithmetic and geometry constrain counting problems. Start with [Three marks and a ruler](research/ruler/index.html), an interactive example you can open offline in a browser.

## Research

Each investigation keeps its notes, Lean proofs, experiments and checks together.

| Directory | Question |
| --- | --- |
| [Ruler](research/ruler/README.md) | How does an equality test become a distance in Alpöge's arithmetic proofs? |
| [SAT](research/sat/README.md) | When can modular arithmetic certify that a graph coloring is impossible? |
| [Crossing](research/crossing/README.md) | How much does it cost to move information across a grid in a counting algorithm? |

The [reference directory](.reference/alpoge/README.md) records where to obtain the upstream proofs. Links into the downloaded Lean sources work locally after setup.

## Reproduce locally

From the repository root on x86_64 Linux with Nix flakes enabled, run

```sh
nix develop
./fetch
./check
```

The shell pins Lean 4.34.1. The fetch script verifies the archives, extracts the corpus and prepares project 11's Mathlib cache. Allow several gigabytes for the first build. Run an individual check with `./research/ruler/check`, `./research/sat/check` or `./research/crossing/check`.

The Python experiments also run independently of Lean and the reference download.

```sh
python3 -B -m unittest discover -s research/sat
python3 -B -m unittest discover -s research/crossing
python3 -B research/crossing/budget.py
```
