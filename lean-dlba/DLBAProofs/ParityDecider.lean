import DLBAParity.Lemmas
import DLBAParity.Targets
import DLBAProofs.EventuallyDecides
import DLBAProofs.EventuallyConstantParity

/-!
# DP-012 `ParityDecider` (MAIN)

By the bridge DP-014 (`ParityFromEventual`, inlined here): `EventuallyDecides` (DP-008, `DLBAProofs.EventuallyDecides`)
and `EventuallyConstantParity` (DP-011, `DLBAProofs.EventuallyConstantParity`) give one machine deciding `BBOdd`.
Written by Claude (Anthropic) agents for a user, see the pull request.
-/

namespace DLBAParity.Solved

theorem ParityDecider : DLBAParity.Targets.ParityDecider := by
  obtain ⟨N, b, hb⟩ := Solved.EventuallyConstantParity
  exact Solved.EventuallyDecides BBOdd N b hb

end DLBAParity.Solved
