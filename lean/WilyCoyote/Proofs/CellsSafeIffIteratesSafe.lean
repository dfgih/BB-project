import WilyCoyote.Proofs.AstraBridge
/-!
# WC-148 `CellsSafeIffIteratesSafe`

From GPT-6.3 Astra (busy-beaver-results-2026-12-13, ported in `AstraBridge.lean`): both
cores are equivalent to full propagation of the stream map (`wcEquiv`, `allEquiv`).
Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

theorem CellsSafeIffIteratesSafe : Targets.CellsSafeIffIteratesSafe :=
  Review.wcEquiv.symm.trans Review.allEquiv

end WilyCoyote.Solved
