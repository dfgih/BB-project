import DLBAProofs.RightEndN6
import DLBAProofs.N4Main

/-!
# DP-018 `RightEndEvenShorter`

For an even number of states, a machine that halts on the right end marker is beaten by a
machine that halts later. n = 2 from `Solved.BB2`, n = 6 from `N6Right.rightEnd_6`, n ≥ 8 from
the general bound, all inside `N6Right.rightEnd_of_4`; the n = 4 case is `N4C.rightEnd_4`.
-/
namespace DLBAParity.Solved

theorem RightEndEvenShorter : Targets.RightEndEvenShorter :=
  N6Right.rightEnd_of_4 N4C.rightEnd_4

end DLBAParity.Solved

