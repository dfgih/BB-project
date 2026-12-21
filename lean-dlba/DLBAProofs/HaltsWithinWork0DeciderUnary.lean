import DLBAParity.Targets
import DLBAProofs.HwDecClose
import DLBAProofs.HaltBound
import DLBAProofs.BBExists

/-!
# DP-038 `HaltsWithinWork0DeciderUnary`

`DLBAParity.HwDec6.Close.dp038` (the universal brute-force DLBA of the `HwDec…` files) applied to
`Solved.HaltBound` (DP-001) and `Solved.BBExists` (DP-002).
-/
namespace DLBAParity.Solved

theorem HaltsWithinWork0DeciderUnary : DLBAParity.Targets.HaltsWithinWork0DeciderUnary :=
  DLBAParity.HwDec6.Close.dp038 DLBAParity.Solved.HaltBound DLBAParity.Solved.BBExists

end DLBAParity.Solved
