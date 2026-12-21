import DLBAParity.Lemmas
import DLBAParity.Targets
import DLBAProofs.SweepLadder

/-!
# DP-030 is false: the 5-state sweep ladder beats the measured law

`Targets.ChampionLaw5` claims that `(4L+6)·2^L − 1` is the longest halting run of a 5-state
machine on a tape of `L` blank cells for infinitely many `L`. The 5-state sweep-ladder machine
`oddLadder 2` (proved in `DLBAProofs.SweepLadder` to halt after `(4L+6)·2^L + L − 2` steps at
tape length `L`) runs *longer* than the law at every `L ≥ 2`, so the upper-bound clause of
`ChampLawAt 5 L 4 6 0 (-1)` fails for every `L ≥ 2` and `ChampionLaw5` is refuted.
-/

namespace DLBAParity.Solved

open DLBAParity

/-- The 5-state ladder's runtime at tape length `L`, as a natural number. -/
private theorem ladder5_time (L : Nat) (hL : 2 ≤ L) :
    ((2*2)*(L+1) + 2) * 2^L + L - 2 = (4*L+6) * 2^L + (L - 2) := by
  have hcoef : (2*2)*(L+1) + 2 = 4*L + 6 := by omega
  rw [hcoef]
  omega

/-- The value of the measured law at tape length `L`, in terms of `2^L`. -/
private theorem law5_value (L : Nat) :
    lawValue 4 6 0 (-1) L = (((4*L+6) * 2^L : Nat) : Int) - 1 := by
  unfold lawValue
  have hB : (((4 : Nat) : Int) * (L : Int) + 6) * ((2^L : Nat) : Int)
      = (((4*L+6) * 2^L : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul]
    rfl
  rw [hB]
  omega

/-- At every tape length `L ≥ 2`, some 5-state machine runs longer than `(4L+6)·2^L − 1`. -/
theorem not_champLawAt_five (L : Nat) (hL : 2 ≤ L) :
    ¬ ChampLawAt 5 L 4 6 0 (-1) := by
  intro h
  obtain ⟨hupper, -⟩ := h
  have hrun := oddLadder_halts_L 2 L (by decide) (by omega)
  have hle := hupper (by decide) (oddLadder 2)
    (((2*2)*(L+1) + 2) * 2^L + L - 2) hrun
  rw [law5_value L, ladder5_time L hL] at hle
  have hA : (((4*L+6) * 2^L + (L - 2) : Nat) : Int)
      = (((4*L+6) * 2^L : Nat) : Int) + ((L - 2 : Nat) : Int) := Int.natCast_add _ _
  rw [hA] at hle
  have hnn : (0 : Int) ≤ ((L - 2 : Nat) : Int) := Int.natCast_nonneg _
  omega

/-- **DP-030 is refuted.** -/
theorem not_championLaw5 : ¬ Targets.ChampionLaw5 := by
  intro h
  obtain ⟨L, hL, hlaw⟩ := h 2
  exact not_champLawAt_five L hL hlaw

end DLBAParity.Solved
