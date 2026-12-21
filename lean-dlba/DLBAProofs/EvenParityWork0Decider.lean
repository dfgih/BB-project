import DLBAParity.Lemmas
import DLBAParity.Targets
import DLBAProofs.ParityWork0Decider
import DLBAProofs.EventuallyConstantParity

/-!
# DP-035 `EvenParityWork0Decider`

`BBEven n` is false for every `n ≥ 8` (`BB_DLBA(n, 2)` is odd there by DP-011, and the value is unique),
so `BBEven` is eventually constant and `DP034.eventuallyWork0` applies.
Written by Claude (Anthropic) agents for a user, see the pull request.
-/

namespace DP034
open DLBAParity

/-- `BBEven` is Work0-decidable. -/
theorem dp035 : Targets.EvenParityWork0Decider := by
  refine eventuallyWork0 BBEven 8 False fun n hn => ⟨fun ⟨v, hv, hve⟩ => ?_, False.elim⟩
  obtain ⟨w, hw, hwo⟩ := DP011.bbOdd_ge8 n hn
  have := isBB_unique n v w hv hw
  omega

end DP034

namespace DLBAParity.Solved

theorem EvenParityWork0Decider : DLBAParity.Targets.EvenParityWork0Decider := DP034.dp035

end DLBAParity.Solved
