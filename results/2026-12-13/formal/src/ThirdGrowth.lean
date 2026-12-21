import ThirdEnd
import Rank17
namespace BB.Seventeen.Three
open Cross (arrow)
abbrev G2 (j : Nat) := fOmegaMul 2 j
abbrev J := fOmegaMul 3 0

theorem zg (k m : Nat) : m+1≤Z k m := by
  induction k generalizing m with
  | zero =>
    have d := fallBase yg1 (2*m+3) 1
    rw [Z];omega
  | succ k ih => exact Nat.le_trans (by omega) (inc ih (2*m+3) 1)

theorem zb (k m : Nat) : G2 k m ≤ Z k m := by
  induction k generalizing m with
  | zero =>
    have a := (fOmegaMul_props 2 0).mono m (2*m+2) (by omega)
    exact Nat.le_trans a (Nat.le_of_lt (tall (2*m+2)))
  | succ k ih =>
    have t := raise (zg k) ih (fOmegaMul_props 2 k) m 1
    have d := iter_mono_steps (Z k) (fun x => Nat.le_trans (Nat.le_succ _) (zg _ _))
      (show 2*m+2≤2*m+3 by omega) 1
    exact Nat.le_trans t d

theorem rootZ (k : Nat) : k+1≤Z k 1 := by
  induction k with
  | zero => exact Nat.le_trans (by decide : 1≤2) (zg 0 1)
  | succ k ih =>
    have a := inc (zg k) 4 (Z k 1)
    rw [Z,show 2*1+3=4+1 by decide,iter_add]
    exact Nat.le_trans (by omega) a

theorem above (k : Nat) : J k < fall Z (k+1) 1 := by
  have a : J k≤Z k (Z k 1) :=
    Nat.le_trans ((fOmegaMul_props 2 k).mono _ _ (Nat.le_trans (Nat.le_succ _) (rootZ k))) (zb _ _)
  have d := inc (zg k) 3 (iter (Z k) 2 1)
  have c : J k<Z (k+1) 1 := by
    rw [Z,show 2*1+3=3+2 by decide,iter_add]
    exact Nat.lt_of_le_of_lt a (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0<3)) d)
  rw [fall]
  exact Nat.lt_of_lt_of_le c (Nat.le_trans (Nat.le_add_right _ _) (fallBase zg _ _))

theorem initial : H (arrow 31 4) ≤ fall Y 1 1 := by
  have a := doubleH _ seedM
  have b := yg1 0 (Y 0 (Y 0 (Y 0 1)))
  have c : fall Y 1 1 = iter (Y 0) 4 1 := by
    have e (x : Nat) : Y 1 x=iter (Y 0) (2*x+2) 1 := rfl
    rw [fall,fall,e,show 2*1+2=4 by decide]
  rw [c,iter_succ _ 3,iter_succ _ 2,iter_succ _ 1,iter_succ _ 0,iter_zero]
  exact Nat.le_trans a (Nat.le_trans (Nat.le_add_right _ 1) b)

theorem stepRank (x y : Nat) (h : x≤y) : J x≤J y :=
  (fOmegaMul_props 3 0).mono _ _ h
end BB.Seventeen.Three
