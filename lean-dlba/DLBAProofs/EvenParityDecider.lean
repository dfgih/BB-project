import DLBAParity.Lemmas
import DLBAParity.Targets
import DLBAProofs.NegationClosed
import DLBAProofs.OddBB
import DLBAProofs.ParityDecider

/-!
# DP-013 `EvenParityDecider`

By the bridge DP-015 (`EvenFromOdd`, inlined here): `ParityDecider` (DP-012), `NegationClosed` (DP-009,
`DLBAProofs.NegationClosed`) and existence of the busy beaver value (`OddBB.bbExists_core`, from `HaltBound`;
each `n ≥ 1` has exactly one value, so even means not odd).
Written by Claude (Anthropic) agents for a user, see the pull request.
-/

namespace DLBAParity.Solved
open DLBAParity

theorem EvenParityDecider : DLBAParity.Targets.EvenParityDecider := by
  obtain ⟨q, hq, M, hM⟩ := Solved.NegationClosed BBOdd Solved.ParityDecider
  refine ⟨q, hq, M, fun n hn => ?_⟩
  rw [hM n hn]
  show ¬BBOdd n ↔ BBEven n
  constructor
  · intro hNotOdd
    obtain ⟨v, hv⟩ := OddBB.bbExists_core n hn
    refine ⟨v, hv, ?_⟩
    refine Classical.byContradiction fun hne => ?_
    exact hNotOdd ⟨v, hv, by omega⟩
  · rintro ⟨v, hv, hmodv⟩ ⟨w, hw, hmodw⟩
    have := isBB_unique n v w hv hw
    omega

end DLBAParity.Solved
