import WilyCoyote.Proofs.AstraPeriod
/-!
# WC-150 `CellsSafeFromBounded`

`boundedSafety` of GPT-6.3 Astra (busy-beaver-results-2026-12-13, ported in
`AstraPeriod.lean`): a first signal always arrives inside the window, so the bounded
core gives the full one.
Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

theorem CellsSafeFromBounded : Targets.CellsSafeFromBounded :=
  fun h => Review.boundedSafety.2 h

end WilyCoyote.Solved
