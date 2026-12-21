import Static17
import Growth17
namespace BB.Seventeen
open Cross (arrow arrowBound)

theorem fifteen : Y 0 0=15 := by rfl

theorem start19b : arrow 23 4 < U19 := by
  have a := arrowBound 23 4 32 (by decide) (by decide)
  have e := yInput 15 24 32 (by decide) (by decide) (by decide)
  unfold U19
  rw [iter_succ _ 1,iter_succ _ 0,iter_zero,fifteen]
  exact Nat.lt_of_le_of_lt a e

theorem above19 : F (arrow 23 4)<V19 := by
  have p : FGHProps F := fOmegaMul_props 2 0
  have e := Nat.le_of_lt start19b
  have q (x : Nat) : x≤2*x := by omega
  unfold V19
  exact Nat.lt_of_le_of_lt (p.mono _ _ (Nat.le_trans e (q _))) (tall _)

theorem lowerM : 32≤M := by
  have a : 32≤fFin 2 4 := by decide
  have b := fPlus_mono_idx fZero_props (by decide : 2≤3) 4 (by decide)
  have c := peak 3
  have d := fallBase pg 3 (P 4 0)
  unfold M
  rw [fall]
  exact Nat.le_trans a (Nat.le_trans b (Nat.le_trans c (Nat.le_trans (Nat.le_add_right _ _) d)))

theorem seedM : 32≤Y 0 1 := by
  rw [Y,show 2*1+2=4 by decide]
  have d := lowerM
  unfold M at d
  exact Nat.le_trans d (Nat.le_add_right _ 1)

theorem doubleH (x : Nat) (h : 32≤x) :
    H (arrow 31 4) ≤ Y 0 (Y 0 x) := by
  have e := arrowBound 31 4 32 (by decide) (by decide)
  have g := yInput x 32 32 (by omega) (by decide) (by omega)
  have a := Nat.le_of_lt (Nat.lt_of_le_of_lt e g)
  exact Nat.le_trans ((fOmegaMul_props 1 0).mono _ _ a) (yb 0 _)

end BB.Seventeen
#print axioms BB.Seventeen.accepted19
#print axioms BB.Seventeen.above19
