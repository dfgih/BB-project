import Rows17
import CrossGrowth
namespace BB.Seventeen
abbrev H := fOmegaMul 1 0
abbrev G (j : Nat) := fOmegaMul 1 j
abbrev F := fOmegaMul 2 0

theorem inc {f : Nat → Nat} (p : ∀ m,m+1 ≤ f m) (j x : Nat) : x+j≤iter f j x := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => exact Nat.le_trans (Nat.succ_le_succ ih) (p _)

theorem raise {f g : Nat → Nat} (p : ∀ m,m+1 ≤ f m) (e : ∀ m,g m≤f m)
    (hg : FGHProps g) (x b : Nat) : fNext g x ≤ iter f (2*x+2) b := by
  have a (n : Nat) : iter g n x ≤ iter f n (iter f (x+2) b) := by
    induction n with
    | zero => exact Nat.le_trans (show x≤b+(x+2) by omega) (inc p _ _)
    | succ n ih => exact Nat.le_trans (hg.mono _ _ ih) (e _)
  have d := a x
  rw [←iter_add,show x+(x+2)=2*x+2 by omega] at d
  exact d

theorem pg (k m : Nat) : m+1≤P k m := by
  induction k generalizing m with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (by omega) (inc ih (2*m+2) 0)

theorem p2 (k m : Nat) : 2*m+2≤P (k+1) m :=
  Nat.le_trans (by omega) (inc (pg k) (2*m+2) 0)

theorem pb (k m : Nat) : fFin k m≤P k m := by
  induction k generalizing m with
  | zero => exact Nat.le_refl _
  | succ k ih => exact raise (pg k) ih (fFin_props k) m 0

theorem rootP (k : Nat) : k+1≤P k 0 := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (Nat.succ_le_succ ih) (pg k _)

theorem peak (k : Nat) : fFin k (k+1) ≤ P (k+1) 0 :=
  Nat.le_trans ((fFin_props k).mono _ _ (rootP k)) (pb k _)

theorem fallBase {f : Nat → Nat → Nat} (p : ∀ k m,m+1≤f k m) (k m : Nat) :
    m+k≤fall f k m := by
  induction k generalizing m with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [fall]
    exact Nat.le_trans (show m+(k+1)≤f (k+1) m+k by have := p (k+1) m;omega) (ih _)

theorem yInput (x k y : Nat) (hk : k≤2*x+1) (hy : 1≤y) (e : y≤2*x+2) :
    fFin k y<Y 0 x := by
  have a := fPlus_mono_idx fZero_props hk _ hy
  have b := (fFin_props (2*x+1)).mono _ _ e
  have c := peak (2*x+1)
  have d := fallBase pg (2*x+1) (P (2*x+2) 0)
  exact Nat.lt_succ_of_le (Nat.le_trans a (Nat.le_trans b (Nat.le_trans c
    (Nat.le_trans (Nat.le_add_right _ _) d))))

theorem yg (k m : Nat) : 2*m+2≤Y k m := by
  induction k generalizing m with
  | zero =>
    have a := fallBase pg (2*m+2) 0
    rw [Y];omega
  | succ k ih =>
    have p (x : Nat) : x+1≤Y k x := Nat.le_trans (by omega) (ih x)
    exact Nat.le_trans (by omega) (inc p (2*m+2) 1)
theorem yg1 (k m : Nat) : m+1≤Y k m := Nat.le_trans (by omega) (yg k m)

theorem yb (k m : Nat) : G k m≤Y k m := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero => exact Nat.le_trans (by decide : H 0≤2) (yg 0 0)
    | succ m => exact Nat.le_of_lt (yInput _ (m+1) (m+1) (by omega) (by omega) (by omega))
  | succ k ih => exact raise (yg1 k) ih (fOmegaMul_props 1 k) m 1

theorem rootY (k : Nat) : k+1≤Y k 1 := by
  induction k with
  | zero => exact Nat.le_trans (by decide : 1≤4) (yg 0 1)
  | succ k ih =>
    have a := inc (yg1 k) 3 (Y k 1)
    rw [Y,show 2*1+2=3+1 by decide,iter_add]
    exact Nat.le_trans (by omega) a

theorem tall (k : Nat) : F k < fall Y (k+1) 1 := by
  have a : F k≤Y k (Y k 1) :=
    Nat.le_trans ((fOmegaMul_props 1 k).mono _ _ (Nat.le_trans (Nat.le_succ _) (rootY k))) (yb _ _)
  have d := inc (yg1 k) 2 (iter (Y k) 2 1)
  have c : F k<Y (k+1) 1 := by
    rw [Y,show 2*1+2=2+2 by decide,iter_add]
    exact Nat.lt_of_le_of_lt a (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0<2)) d)
  rw [fall]
  exact Nat.lt_of_lt_of_le c (Nat.le_trans (Nat.le_add_right _ _) (fallBase yg1 _ _))

end BB.Seventeen
