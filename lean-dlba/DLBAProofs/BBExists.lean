import DLBAParity.Lemmas
import DLBAProofs.BBExistsFromBound
import DLBAProofs.HaltBound
/-!
# DP-002 `BBExists`
 
The busy beaver value exists for every `n ≥ 1`.
 
Proof. `HaltBound` (DP-001) says every halting time is below `n * (n + 2) * 2 ^ n`, and
`BBExistsFromBound` (DP-003) turns that bound into a largest halting time.
 
The question comes from opfromthestart (https://github.com/gamer6969795/BB-project).
-/
namespace DLBAParity.Solved
 
theorem BBExists : Targets.BBExists := BBExistsFromBound HaltBound
 
end DLBAParity.Solved
