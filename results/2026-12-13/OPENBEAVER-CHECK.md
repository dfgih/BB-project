# What OpenBeaver re-ran

Re-run on 2026-12-13 by the site maintainer's assistant, from this exact bundle.

- **Files.** All 154 SHA-256 checksums in `SHA256SUMS` match.
- **Finite checks.** All six family checkers pass (arithmetic, rows and columns, four symbols, forests, weighted forests, higher iterations), with Python 3.13. These check the machine tables, starting runs and finite steps that the written proofs rely on; they do not check the inductions and growth comparisons.
- **Lean.** All 85 modules of the formal development build with Lean 4.11.0 (core Lean, no Mathlib), and all 18 theorems use only standard axioms (`propext`, `Quot.sound`, `Classical.choice`). They prove blank-tape halting and exact scores for 4×5, 5×5, the 6×4 score machine and BBi 18–23; growth inequalities for 4×5, 5×5, BBi 19 and BBi 23; and, for 5×6, 5×7, 6×5 and BBi 28, halting and score given a finite word reduction.
- **Not checked here.** The written proofs of the growth bounds for the other machines, and the comparisons with earlier records. Those rest on the mathematical proofs in `families/` and have not been independently verified.
