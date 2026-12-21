import DLBAProofs.OddFromEndMarkers
import DLBAProofs.HeadParity
import DLBAProofs.InteriorHaltsShorter
import DLBAProofs.BBExists
import DLBAProofs.RightEndEvenShorter

/-!
# DP-007 `BB4Odd`

The bridge `OddFromEndMarkers` (DP-019) at n = 4, from `HeadParity`, `InteriorHaltsShorter`,
`RightEndEvenShorter` and `BBExists`. (The general statement `AlwaysOdd` is DP-010.)
-/
namespace DLBAParity.Solved

theorem BB4Odd : Targets.BB4Odd :=
  OddFromEndMarkers HeadParity InteriorHaltsShorter RightEndEvenShorter BBExists 4 (by decide)

end DLBAParity.Solved
