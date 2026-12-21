import DLBAParity.Lemmas
import DLBAParity.Targets
import DLBAProofs.OddBB
import DLBAProofs.EvenBB

/-!
# DP-011 `EventuallyConstantParity`

`BB_DLBA(n, 2)` is odd for every `n ≥ 8`:
* odd `n`: `OddBB.bbOdd_of_odd`;
* even `n ≥ 8`: `T6.even_odd`, from the exact value `(n^2+n-4)·2^n + 2n + 3` (`T6.t6`).
So the parity is eventually constant (always odd from `n = 8`). This does **not** prove `AlwaysOdd`
(DP-010): the cases `n = 4` and `n = 6` are not covered.
Written by Claude (Anthropic) agents for a user, see the pull request.
-/

namespace DP011
open DLBAParity

/-- `BBOdd n` for every `n ≥ 8`. -/
theorem bbOdd_ge8 (n : Nat) (hn : 8 ≤ n) : BBOdd n := by
  by_cases hev : n % 2 = 0
  · exact T6.even_odd n hn hev
  · exact OddBB.bbOdd_of_odd n (by omega) (by omega)

end DP011

namespace DLBAParity.Solved

theorem EventuallyConstantParity : DLBAParity.Targets.EventuallyConstantParity :=
  ⟨8, True, fun n hn => ⟨fun _ => trivial, fun _ => DP011.bbOdd_ge8 n hn⟩⟩

end DLBAParity.Solved
