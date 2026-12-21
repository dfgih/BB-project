import CrossZ
namespace BB.Cross
open Pairs (gainIter seedIter twiceIter)
abbrev H := fOmegaMul 1 0
abbrev W := fOmegaMul 1 1

theorem next (k p : Nat) : T (k+1) p = iter (T k) (p+1) 2 := rfl
theorem gain (k p : Nat) : p+2≤T k p := by
  induction k generalizing p with
  | zero => change p+2 ≤ p+3;omega
  | succ k ih =>
    rw [next]
    have g := gainIter ih (p+1) 2
    omega
theorem baseGain (k : Nat) : 2*k+5 ≤ T k 2 := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [next]
    have e := seedIter (gain k) 2 2
    omega
theorem monoT (k : Nat) {x y} (h : x≤y) : T k x ≤ T k y := by
  cases k with
  | zero => exact Nat.add_le_add_right h 3
  | succ k =>
    exact iter_mono_steps (T k) (fun a => Nat.le_trans (by omega) (gain k a)) (Nat.succ_le_succ h) 2

theorem twiceT (k x u : Nat) (hu : 1≤u) (hx : 2*u≤x) : 2*fFin k u ≤ T k x := by
  induction k generalizing x u with
  | zero => change 2*(u+1)≤x+3;omega
  | succ k ih =>
    have start := gainIter (gain k) u 2
    have d := twiceIter (fFin_props k) ih u (iter (T k) u 2) u hu (by omega)
    rw [←iter_add] at d
    exact Nat.le_trans d (iter_mono_steps (T k) (fun a => Nat.le_trans (by omega) (gain k a))
      (show u+u≤x+1 by omega) 2)

theorem gGain (k p : Nat) : p+2≤G k p := by
  induction k generalizing p with
  | zero => exact gain 0 _
  | succ k ih => exact Nat.le_trans (gain (k+1) p) (Nat.le_trans (Nat.le_add_right _ 2) (ih _))
theorem top (k p : Nat) : T k p ≤ G k p := by
  cases k with
  | zero => exact Nat.le_refl _
  | succ k => exact Nat.le_trans (Nat.le_add_right _ 2) (gGain k _)
theorem zGain (p : Nat) : p+2≤Z p := by
  exact Nat.le_trans (Nat.le_trans (by omega) (baseGain p)) (top p 2)
theorem twiceZ (x u : Nat) (hu : 1≤u) (hx : 2*u≤x) : 2*H u ≤ Z x := by
  cases x with
  | zero => omega
  | succ x =>
    have k := baseGain (x+1)
    have j : H u ≤ fFin x u := fPlus_mono_idx fZero_props (show u≤x by omega) u hu
    exact Nat.le_trans (Nat.mul_le_mul_left 2 j)
      (Nat.le_trans (twiceT x (T (x+1) 2) u hu (by omega)) (top x _))

theorem zHigh (p : Nat) (hp : 2≤p) : 119≤Z p := by
  have k (i x : Nat) (h : 2≤i) (e : 2≤x) : T 2 2 ≤ G i x := by
    induction h generalizing x with
    | refl => exact Nat.le_trans (monoT _ e) (top 2 x)
    | @step i _ ih => exact ih (T (i+1) x) (Nat.le_trans (by omega) (gain _ _))
  exact k p 2 hp (Nat.le_refl _)

def arrow : Nat → Nat → Nat
  | 0,x => 2*x
  | i+1,x => iter (arrow i) x 1
def n := iter H 6 (arrow 11 5)

theorem arrowPos (i x : Nat) (hx : 1≤x) : 1≤arrow i x := by
  induction i generalizing x with
  | zero => change 1≤2*x;omega
  | succ i ih =>
    change 1≤iter (arrow i) x 1
    clear hx
    induction x with
    | zero => exact Nat.le_refl _
    | succ x h => exact ih _ h

theorem arrowBound (i x y : Nat) (hx : 1≤x) (hy : x≤y) : arrow i x ≤ fFin (i+1) y := by
  induction i generalizing x y with
  | zero =>
    have d := iter_ge_add_pos fZero fZero_props.gt_pos y y (by omega)
    exact Nat.le_trans (show 2*x≤y+y by omega) d
  | succ i ih =>
    have it (j : Nat) : iter (arrow i) j 1 ≤ iter (fFin (i+1)) j y := by
      induction j with
      | zero => exact (show 1≤y by omega)
      | succ j g =>
        have a : 1≤iter (arrow i) j 1 := by
          clear g
          induction j with
          | zero => exact Nat.le_refl _
          | succ j t => exact arrowPos i _ t
        exact ih _ _ a g
    exact Nat.le_trans (it x) (iter_mono_steps _ (fFin_props (i+1)).ge_self hy y)

theorem initialBridge (i x y : Nat) (hx : 1≤x) (hy : x≤y) (hi : i+1≤y) :
    iter H 6 (arrow i x) ≤ iter H 7 y := by
  have e : arrow i x ≤ H y := Nat.le_trans (arrowBound i x y hx hy)
    (fPlus_mono_idx fZero_props hi y (by omega))
  exact Nat.le_trans (iter_mono_arg H (fOmegaMul_props 1 0).mono 6 e) (Nat.le_of_eq (iter_add H 6 1 y).symm)
theorem nBound : n≤iter H 7 28 := initialBridge 11 5 28 (by decide) (by decide) (by decide)

end BB.Cross
