import DLBAProofs.OddFromEndMarkers
import DLBAProofs.HeadParity
import DLBAProofs.InteriorHaltsShorter
import DLBAProofs.BBExists
import DLBAProofs.RightEndEvenShorter

/-!
# DP-010 `AlwaysOdd`

The bridge `OddFromEndMarkers` (DP-019) applied to `HeadParity` (DP-016),
`InteriorHaltsShorter` (DP-017), `RightEndEvenShorter` (DP-018) and `BBExists`.
-/
namespace DLBAParity.Solved

theorem AlwaysOdd : Targets.AlwaysOdd :=
  OddFromEndMarkers HeadParity InteriorHaltsShorter RightEndEvenShorter BBExists

end DLBAParity.Solved

