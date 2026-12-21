import ThirdGrowth
namespace BB.Seventeen.Three
open Compressed66
def Bnd (x : Nat) := 4*x+12
theorem ge (x : Nat) : x≤Bnd x := by unfold Bnd;omega
theorem pos (x : Nat) : 1≤Bnd x := by unfold Bnd;omega

theorem liftIter {f g : Nat → Nat} (p : FGHProps g) (e : ∀ x, Bnd (f x) ≤ g (Bnd x))
    (j x : Nat) : Bnd (iter f j x) ≤ iter g j (Bnd x) := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => exact Nat.le_trans (e _) (p.mono _ _ ih)

theorem liftNext {f g : Nat → Nat} (p : FGHProps g) (e : ∀ x, Bnd (f x) ≤ g (Bnd x))
    (j b x : Nat) (hj : j+1≤Bnd x) (hb : Bnd b≤16) (hb' : Bnd b≤Bnd x ∨ 16≤g (Bnd x)) :
    Bnd (iter f j b) ≤ fNext g (Bnd x) := by
  have a := liftIter p e j b
  have t : Bnd b≤iter g 1 (Bnd x) := by
    rcases hb' with h|h
    · exact Nat.le_trans h (p.ge_self _)
    · exact Nat.le_trans hb h
  have c := Nat.le_trans a (iter_mono_arg g p.mono j t)
  rw [←iter_add] at c
  exact Nat.le_trans c (iter_mono_steps g p.ge_self hj _)

theorem twiceFin (m : Nat) : 2*m ≤ fFin 1 m := by
  have e (x : Nat) : x+1 ≤ fZero x := Nat.le_refl _
  exact Nat.le_trans (show 2*m≤m+m by omega) (inc e m m)

theorem pOne (m : Nat) : P 1 m=2*m+2 := by
  have a (j : Nat) : iter (P 0) j 0=j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iter_succ,ih];rfl
  exact a _

theorem capP (k m : Nat) : Bnd (P (k+1) m) ≤ fFin (k+1) (Bnd m) := by
  induction k generalizing m with
  | zero =>
    rw [Nat.zero_add,pOne]
    exact Nat.le_trans (by unfold Bnd;omega) (twiceFin _)
  | succ k ih =>
    exact liftNext (fFin_props (k+1)) ih (2*m+2) 0 m
      (by unfold Bnd;omega) (by decide) (.inl (by unfold Bnd;omega))

theorem save (x : Nat) : Bnd (x+1)≤2*Bnd x := by unfold Bnd;omega

theorem capFall {f : Nat → Nat → Nat} {g : Nat → Nat} (p : FGHProps g)
    (k n : Nat) (h : ∀ j x,j+1≤k → Bnd (f (j+1) x)≤g (Bnd x)) :
    Bnd (fall f k n) ≤ iter g k (Bnd n) := by
  induction k generalizing n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have a := ih (f (k+1) n) fun j x e => h j x (by omega)
    rw [iter_add]
    exact Nat.le_trans a (iter_mono_arg _ p.mono _ (h k n (Nat.le_refl _)))

theorem capLow (q x : Nat) (hq : 1≤q) (e : q+1≤Bnd x) : Bnd (fall P q 0 + 1)≤H (Bnd x) := by
  have p := fFin_props q
  have a := capFall (f:=P) p q 0 (fun j z e =>
    Nat.le_trans (capP j z) (fPlus_mono_idx fZero_props e _ (pos _)))
  have d := Nat.le_trans (save _) (Nat.le_trans (twiceFin _)
    (fPlus_mono_idx fZero_props hq _ (pos (fall P q 0))))
  have b : Bnd (fall P q 0+1) ≤ iter (fFin q) (q+1) (Bnd x) :=
    Nat.le_trans d (p.mono _ _ (Nat.le_trans a
      (iter_mono_arg _ p.mono q (by unfold Bnd;omega))))
  have c : Bnd (fall P q 0+1) ≤ fFin (q+1) (Bnd x) :=
    Nat.le_trans b (iter_mono_steps _ p.ge_self e _)
  exact Nat.le_trans c (fPlus_mono_idx fZero_props e _ (pos _))

theorem gapG (k m : Nat) : 16≤G k (Bnd m) := by
  have a := Nat.le_trans (show 16≤2*Bnd m by unfold Bnd;omega) (twiceFin _)
  have c : fFin 1 (Bnd m) ≤ fFin (Bnd m) (Bnd m) := fPlus_mono_idx fZero_props (pos m) (Bnd m) (pos m)
  have b : 16≤H (Bnd m) := Nat.le_trans a c
  exact Nat.le_trans b (fPlus_mono_idx (fOmegaMul_props 1 0) (Nat.zero_le k) _ (pos _))

theorem capY (k m : Nat) : Bnd (Y k m) ≤ G k (Bnd m) := by
  induction k generalizing m with
  | zero => exact capLow (2*m+2) m (by omega) (by unfold Bnd;omega)
  | succ k ih =>
    exact liftNext (fOmegaMul_props 1 k) ih (2*m+2) 1 m
      (by unfold Bnd;omega) (by decide) (.inr (gapG k m))

theorem capMid (q x : Nat) (e : q+1≤Bnd x) : Bnd (fall Y q 1)≤F (Bnd x) := by
  have p : FGHProps (G q) := fOmegaMul_props 1 q
  have a := capFall (f:=Y) p q 1 fun j z w =>
    Nat.le_trans (capY j.succ z) (fPlus_mono_idx (fOmegaMul_props 1 0) w _ (pos _))
  have d := iter_mono_arg _ p.mono q (show Bnd 1≤iter (G q) 1 (Bnd x) from gapG q x)
  rw [←iter_add] at d
  have b : Bnd (fall Y q 1)≤G (q+1) (Bnd x) := Nat.le_trans a (Nat.le_trans d (iter_mono_steps _ p.ge_self e _))
  exact Nat.le_trans b (fPlus_mono_idx (fOmegaMul_props 1 0) e _ (pos _))

theorem gapG2 (k m : Nat) : 16≤G2 k (Bnd m) := by
  have a : 16≤F (Bnd m) := gapG (Bnd m) m
  exact Nat.le_trans a (fPlus_mono_idx (fOmegaMul_props 2 0) (Nat.zero_le k) _ (pos _))

theorem capZ (k m : Nat) : Bnd (Z k m) ≤ G2 k (Bnd m) := by
  induction k generalizing m with
  | zero => exact capMid (2*m+3) m (by unfold Bnd;omega)
  | succ k ih =>
    exact liftNext (fOmegaMul_props 2 k) ih (2*m+3) 1 m
      (by unfold Bnd;omega) (by decide) (.inr (gapG2 k m))

end BB.Seventeen.Three
