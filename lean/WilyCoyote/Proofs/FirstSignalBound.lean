import WilyCoyote.Proofs.AstraPeriod
/-!
# WC-147 `FirstSignalBound`

`firstTimeBound` of GPT-6.3 Astra (busy-beaver-results-2026-12-13, ported in
`AstraPeriod.lean`): with the explicit period, a first signal at or after tick
`2^k - 4` would already have arrived one period earlier.
Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

theorem FirstSignalBound : Targets.FirstSignalBound :=
  fun k n hk prior hit => Review.firstTimeBound k n hk prior hit

end WilyCoyote.Solved
