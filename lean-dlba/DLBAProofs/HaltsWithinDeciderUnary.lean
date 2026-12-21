import DLBAParity.Targets
import DLBAProofs.HwDecClose
import DLBAProofs.HaltBound
import DLBAProofs.BBExists

/-!
# DP-033 `HaltsWithinDeciderUnary`

`DLBAParity.HwDec6.Close.dp033` (DP-038 followed by the work-cell-to-halting wrapper `HwDecW0H`)
applied to `Solved.HaltBound` (DP-001) and `Solved.BBExists` (DP-002).
-/
namespace DLBAParity.Solved

theorem HaltsWithinDeciderUnary : DLBAParity.Targets.HaltsWithinDeciderUnary :=
  DLBAParity.HwDec6.Close.dp033 DLBAParity.Solved.HaltBound DLBAParity.Solved.BBExists

end DLBAParity.Solved
