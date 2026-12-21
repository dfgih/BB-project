# Verification

Start with a row in [Results](RESULTS.md). Its eight-digit link selects a table in [Machines](MACHINES.md). To check the SHA-256, hash the ASCII table string, keeping underscores and hyphens and omitting the line ending. The [machine manifest](machine-manifest.json) also gives the full digests.

## Finite checks

Run these commands from the root of the extracted package with Python 3.12 and the standard library. Keep assertions enabled. Each checker runs independently.

| Proof | Command |
|---|---|
| [Arithmetic](families/arithmetic/proof.md) | `python -B families/arithmetic/check.py` |
| [Rows and columns](families/columns/proof.md) | `python -B families/columns/check.py` |
| [Four symbols](families/four-symbol/proof.md) | `python -B families/four-symbol/verify.py` |
| [Forests](families/forests/proof.md) | `python -B families/forests/verify.py` |
| [Weighted forests](families/weighted/proof.md) | `python -B families/weighted/check.py` |
| [Higher iterations](families/higher/proof.md) | `python -B families/higher/verify.py` |

For example, on the 3×7 table the first 53 steps leave five 3s followed by 4556, with B scanning the 4 at position −1. This is a finite check. To see why the machine runs its top loop twice and then halts, follow the rules for the two entries in the [arithmetic proof](families/arithmetic/proof.md). The inductions and growth comparisons in the family proofs cover sizes beyond the finite tests.

## Lean proofs for the lower-bound machines

With Lean 4.11.0 on PATH, run `python formal/check.py` from the package root. The script rebuilds the proofs in a fresh directory. Add `--only BBi23` to select one machine or `--lean PATH` to choose the executable. The `--tables-only` option checks sources and tables in Python and skips compilation.

- **Blank-tape halting and exact scores.** The nine proofs cover 4×5, 5×5, the 6×4 score machine `5388924d` and BBi 18 through 23.
- **Growth.** The proofs for 4×5, 5×5, BBi 19 and BBi 23 also establish specific growth inequalities. The [theorem index](formal/README.md) states each one and links to the code.
- **Conditional proofs.** For 5×6, 5×7, 6×5 and BBi 28, Lean derives halting and the score given a finite word reduction. The [mathematical proof](families/weighted/proof.md) establishes existence of these reductions and the growth estimates.

Use the mathematical proofs for the remaining machines, upper bounds on running time and comparisons with earlier tables. The [source record](SOURCES.md) gives revisions and dates for the comparisons.

## Separate analyses

**[Wily Coyote](auxiliary/wily/README.md).** In `auxiliary/wily`, run `python verify.py --fetch` to download three pinned source files and check the Lean proof. For an offline run use `python verify.py --upstream BB-project` with the matching checkout. The proof gives an explicit onset of periodicity and bounds the time of a first signal in a fixed column. The column number is unbounded. Halting remains open here.

**[Three edits](auxiliary/three-edits/README.md).** In `auxiliary/three-edits`, run `python check.py` and `python cases.py` to check the supplied cases. Run `python reductions/check14.py` for the 14 intermediate reductions. Rebuilding the enumeration also needs a C compiler. See the linked instructions for the full run and the cases that remain open.
