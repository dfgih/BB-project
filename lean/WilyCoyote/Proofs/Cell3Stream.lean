import WilyCoyote.Proofs.AstraLow
/-!
# WC-151 `Cell3Stream`

Cell 3 hears arrive 1, died, arrive 2, arrive 0, over and over, one event per tick from
tick 0.

Proof. The signals of the low cells repeat every four ticks from tick 0
(`Review.lowPeriod`, because the word always starts `1 b c …` and the first three cells
evolve by a four-step cycle). So only ticks 0 to 3 are left, and they are finite
computations of the first four words of the counter. Strong induction on the tick then
gives the stream.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Targets

theorem Cell3Stream : Targets.Cell3Stream := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases h : n < 4
    · rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl <;>
        decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      rw [Review.lowPeriod 3 m (Nat.le_refl 3), ih m (by omega)]
      congr 1
      omega

end WilyCoyote.Solved
