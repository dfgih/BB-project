import DLBAParity.Lemmas
import DLBAProofs.StateSwap
import DLBAProofs.BB3FromPieces
import DLBAProofs.BB3A0L
import DLBAProofs.BB3A0R
import DLBAProofs.BB3A1L
import DLBAProofs.BB3A1R
import DLBAProofs.BB3B0L
import DLBAProofs.BB3B0R
import DLBAProofs.BB3B1L
import DLBAProofs.BB3B1R

/-!
# DP-006 `BB3`: BB_DLBA(3, 2) = 81

The bridge DP-029 (`BB3FromPieces`) applied to `StateSwap` and the eight first-move pieces
DP-021 … DP-028 (`BB3A0L` … `BB3B1R`).
-/

namespace DLBAParity.Solved

theorem BB3 : Targets.BB3 :=
  BB3FromPieces StateSwap BB3A0L BB3A0R BB3A1L BB3A1R BB3B0L BB3B0R BB3B1L BB3B1R

end DLBAParity.Solved
