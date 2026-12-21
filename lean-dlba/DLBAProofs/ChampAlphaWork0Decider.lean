import DLBAParity.Targets
import DLBAProofs.ChampEven
import DLBAProofs.ChampDecFinal

/-!
# DP-036 `ChampAlphaWork0Decider`

`DLBAParity.Dec.dp036_of` (the decider machine, `ChampDecFinal`) applied to
`ChampEven.H1` (rows `n ≥ 4`: `ChampAlpha n α ↔ n even ∧ α = n`) and `ChampT5.H2` (rows `1 ≤ n ≤ 3`: `α ≤ 3`).
-/
namespace DLBAParity.Solved

theorem ChampAlphaWork0Decider : DLBAParity.Targets.ChampAlphaWork0Decider :=
  DLBAParity.Dec.dp036_of DLBAParity.ChampEven.H1 DLBAParity.ChampT5.H2

end DLBAParity.Solved
