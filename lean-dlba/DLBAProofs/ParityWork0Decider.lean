import DLBAParity.Lemmas
import DLBAParity.Targets
import DLBAProofs.Work0Machine
import DLBAProofs.EventuallyConstantParity

/-!
# DP-034 `ParityWork0Decider`

`BBOdd` is eventually constant (DP-011, `Solved.EventuallyConstantParity`), so the counter machine
of `Work0Machine` (hard-coding the answers for `n < N`) writes the parity in the first work cell.
Written by Claude (Anthropic) agents for a user, see the pull request.
-/

namespace DP034
open DLBAParity

/-- An eventually constant property is Work0-decidable. -/
theorem eventuallyWork0 (f : Nat → Prop) (N : Nat) (b : Prop)
    (hc : ∀ n, N ≤ n → (f n ↔ b)) : Work0Decides f := by
  classical
  let ans : Nat → Fin 2 := fun k => if f k then 1 else 0
  refine ⟨N + 5, by omega, wm ans N, fun n _ => ?_⟩
  have hfm : f (min n N) ↔ f n := by
    by_cases h : n ≤ N
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right (by omega), hc N (Nat.le_refl N), hc n (by omega)]
  have hs := wm_spec ans N n
  constructor
  · intro hf
    have : ans (min n N) = 1 := by simp [ans, hfm.mpr hf]
    rwa [this] at hs
  · intro hf
    have : ans (min n N) = 0 := by simp [ans, show ¬ f (min n N) from fun h => hf (hfm.mp h)]
    rwa [this] at hs

/-- `BBOdd` is Work0-decidable. -/
theorem dp034 : Targets.ParityWork0Decider := by
  obtain ⟨N, b, hb⟩ := DLBAParity.Solved.EventuallyConstantParity
  exact eventuallyWork0 BBOdd N b hb

end DP034

namespace DLBAParity.Solved

theorem ParityWork0Decider : DLBAParity.Targets.ParityWork0Decider := DP034.dp034

end DLBAParity.Solved
