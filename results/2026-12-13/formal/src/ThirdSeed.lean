import ThirdUpper
namespace BB.Seventeen.Three
open Cross (arrow)
abbrev arg := H (arrow 31 4)
theorem arrowDouble (j x : Nat) : 2*x ≤ arrow j x := by
  induction j generalizing x with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    change 2*x ≤ iter (arrow j) x 1
    induction x with
    | zero => exact Nat.zero_le _
    | succ x h =>
      rw [iter_succ]
      have t : 1≤iter (arrow j) x 1 := by
        cases x with
        | zero => exact Nat.le_refl _
        | succ x => omega
      exact Nat.le_trans (by omega) (ih (iter (arrow j) x 1))

theorem argSize : 16≤arg := by
  have e : 8≤arrow 31 4 := arrowDouble 31 4
  have q (n : Nat) (h : 1≤n) : 2*n≤H n :=
    Nat.le_trans (twiceFin n) (fPlus_mono_idx fZero_props h n h)
  exact Nat.le_trans (q 8 (by decide)) ((fOmegaMul_props 1 0).mono _ _ e)

theorem termY (i : Nat) : Y i (Y i 1)≤Y (i+1) 1 := by
  have d := inc (yg1 i) 2 (iter (Y i) 2 1)
  have e : Y (i+1) 1=iter (Y i) (2*1+2) 1 := rfl
  rw [e,show 2*1+2=2+2 by decide,iter_add]
  exact Nat.le_trans (Nat.le_add_right _ _) d

theorem seedY (k : Nat) : arg≤Y (k+1) 1 := by
  induction k with
  | zero => exact initial
  | succ k ih =>
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_trans (Nat.le_succ _) (yg1 _ _)) (termY (k+1)))

end BB.Seventeen.Three
