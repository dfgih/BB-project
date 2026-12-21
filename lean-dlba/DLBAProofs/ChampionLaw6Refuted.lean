import DLBAParity.Lemmas
import DLBAParity.Targets
import DLBAProofs.EvenSweepLadder

/-!
# DP-039 is false: the 6-state even sweep ladder beats the measured law

`Targets.ChampionLaw6` claims that `(4L+8)·2^L − 3` is the longest halting run of a 6-state
machine on a tape of `L` blank cells for infinitely many `L`. The 6-state even sweep-ladder
machine `evenLadder 2` (proved in `DLBAProofs.EvenSweepLadder` to halt after
`(4L+10)·2^L − 5` steps at tape length `L`) runs *longer* than the law at every `L ≥ 1`
(`(4L+10)·2^L − 5 > (4L+8)·2^L − 3` since `2·2^L > 2`), so the upper-bound clause of
`ChampLawAt 6 L 4 8 0 (-3)` fails and `ChampionLaw6` is refuted.
-/

namespace DLBAParity.Solved

open DLBAParity

private theorem law6_value (L : Nat) :
    lawValue 4 8 0 (-3) L = (((4*L+8) * 2^L : Nat) : Int) - 3 := by
  unfold lawValue
  have hB : (((4 : Nat) : Int) * (L : Int) + 8) * ((2^L : Nat) : Int)
      = (((4*L+8) * 2^L : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_add, Int.natCast_mul]
    rfl
  rw [hB]
  omega

private theorem ladder6_time (L : Nat) :
    ((2*2)*L + (2*2+6)) * 2^L - 5 = (4*L+10) * 2^L - 5 := by
  have h : (2*2)*L + (2*2+6) = 4*L + 10 := by omega
  rw [h]

/-- At every tape length `L ≥ 1`, some 6-state machine runs longer than `(4L+8)·2^L − 3`. -/
theorem not_champLawAt_six (L : Nat) (hL : 1 ≤ L) :
    ¬ ChampLawAt 6 L 4 8 0 (-3) := by
  intro h
  obtain ⟨hupper, -⟩ := h
  have hrun := evenLadder_halts 2 L (by decide) hL
  have hX5 : 5 ≤ (4*L+10) * 2^L := by
    have h1 : 1 ≤ 2^L := Nat.two_pow_pos L
    have h2 : 10 ≤ 4*L+10 := by omega
    calc 5 ≤ 10 := by omega
      _ = 10 * 1 := by rw [Nat.mul_one]
      _ ≤ (4*L+10) * 2^L := Nat.mul_le_mul h2 h1
  have hle := hupper (by decide) (evenLadder 2) (((2*2)*L + (2*2+6)) * 2^L - 5) hrun
  rw [law6_value L, ladder6_time L, Int.ofNat_sub hX5] at hle
  have hXY : (4*L+8) * 2^L + 2 * 2^L = (4*L+10) * 2^L := by
    rw [← Nat.add_mul]
  have hpow : 2 ≤ 2^L := by
    calc 2 = 2^1 := by decide
      _ ≤ 2^L := Nat.pow_le_pow_right (by decide) hL
  have h1 : (((4*L+10) * 2^L : Nat) : Int) ≤ (((4*L+8) * 2^L + 2 : Nat) : Int) := by
    have hcast : (((4*L+8) * 2^L + 2 : Nat) : Int) = (((4*L+8) * 2^L : Nat) : Int) + 2 := by
      rw [Int.natCast_add]
      rfl
    omega
  have h2 : (4*L+10) * 2^L ≤ (4*L+8) * 2^L + 2 := Int.ofNat_le.mp h1
  have h3 : 2 * 2^L ≤ 2 := by omega
  have h4 : 2^L ≤ 1 := by omega
  omega

/-- **DP-039 is refuted.** -/
theorem not_championLaw6 : ¬ Targets.ChampionLaw6 := by
  intro h
  obtain ⟨L, hL, hlaw⟩ := h 1
  exact not_champLawAt_six L hL hlaw

end DLBAParity.Solved
