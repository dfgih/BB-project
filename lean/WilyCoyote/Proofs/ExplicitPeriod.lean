import WilyCoyote.Proofs.AstraPeriod
/-!
# WC-146 `ExplicitPeriod`

From `explicitPeriod` of GPT-6.3 Astra (busy-beaver-results-2026-12-13, ported in
`AstraPeriod.lean`): cell `3 + i` has period `2^(i+2)` from tick `2^(i+2) - 4` on.
Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved

theorem ExplicitPeriod : Targets.ExplicitPeriod := by
  intro k n hk hn
  obtain ⟨i, rfl⟩ : ∃ i, k = 3 + i := ⟨k - 3, by omega⟩
  have hp : 2 ^ (3 + i - 1) = 2 ^ (i + 2) := by congr 1; omega
  rw [hp] at hn ⊢
  exact (Review.explicitPeriod i n hn).1

end WilyCoyote.Solved
