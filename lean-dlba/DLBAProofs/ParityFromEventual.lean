import Mathlib
import DLBAParity.Lemmas
/-!
# DP-014 `ParityFromEventual`

Bridge: eventual constancy of the parity gives the main target. If `BBOdd n`
is eventually constant (threshold `N`, value `b`), then `EventuallyDecides`
applied to `BBOdd` with that witness yields a machine halting exactly when
`BBOdd n` holds — which is `ParityDecider` by definition.
-/

namespace DLBAParity.Solved

theorem ParityFromEventual : DLBAParity.Targets.ParityFromEventual := by
  intro hEv hConst
  obtain ⟨N, b, hb⟩ := hConst
  exact hEv DLBAParity.BBOdd N b hb

end DLBAParity.Solved
