import DLBAParity.Targets
import DLBAProofs.ChampEven
import DLBAProofs.ChampDecFinal

/-!
# DP-031 `ChampAlphaDecider`

`DLBAParity.Dec.dp031_of` (the decider machine, `ChampDecFinal`) applied to
`ChampEven.H1` (rows `n ≥ 4`: `ChampAlpha n α ↔ n even ∧ α = n`) and `ChampT5.H2` (rows `1 ≤ n ≤ 3`: `α ≤ 3`).
-/
namespace DLBAParity.Solved

theorem ChampAlphaDecider : DLBAParity.Targets.ChampAlphaDecider :=
  DLBAParity.Dec.dp031_of DLBAParity.ChampEven.H1 DLBAParity.ChampT5.H2

end DLBAParity.Solved
