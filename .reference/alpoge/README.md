# Alpöge arithmetic corpus

The [MIT archive](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) distributes the Lean sources in 14 parts. See also [Andrew Sutherland's verification report](https://math.mit.edu/~drew/alpoge-anon-claude/).

From the repository root, run `nix develop --command ./fetch`. The script checks each download against the [SHA-256 manifest](archives/tarballs.sha256), then extracts the release if `Arithmetic/` is absent. It uses project 11's Lake manifest to fetch the pinned dependencies and prepare the Mathlib cache.

Git tracks this note and the checksums. The downloaded archives, extracted projects and build caches remain local. Keep independent notes and experiments under [research](../../research/).
