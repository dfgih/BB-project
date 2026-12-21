import CrossEnd
namespace BB.Cross
open Compressed66
def scale (x : Nat) := 2*x+8

theorem transport {low : Nat} {g f d : Nat → Nat} (p : FGHProps f)
    (inc : ∀ x, x ≤ g x) (bound : ∀ x,low≤x → d (g x) ≤ f (d x))
    (k x y : Nat) (hx : low≤x) (e : d x≤y) :
    d (iter g k x) ≤ iter f k y := by
  induction k with
  | zero => exact e
  | succ k ih =>
    have j := Nat.le_trans hx (iter_ge_self g inc k x)
    exact Nat.le_trans (bound _ j) (p.mono _ _ ih)

theorem capT (k x : Nat) (hx : 2≤x) :
    scale (T k x) ≤ fFin (k+1) (scale x) := by
  induction k generalizing x with
  | zero =>
    have s : 1≤scale x := by unfold scale;omega
    have d := iter_ge_add_pos fZero fZero_props.gt_pos (scale x) (scale x) s
    exact Nat.le_trans (show scale (x+3)≤scale x+scale x by unfold scale;omega) d
  | succ k ih =>
    have e : scale 2 ≤ scale x := by unfold scale;omega
    have p := fFin_props (k+1)
    have g := transport p (fun t => Nat.le_trans (Nat.le_add_right t 2) (gain k t)) ih
      (x+1) 2 (scale x) (by decide) e
    exact Nat.le_trans g (iter_mono_steps _ p.ge_self (show x+1 ≤ scale x by unfold scale;omega) _)

theorem capG (i j x : Nat) (h : i+1≤j) (hx : 2≤x) :
    scale (G i x) ≤ iter (fFin j) (i+1) (scale x) := by
  have p := fFin_props j
  induction i generalizing x with
  | zero =>
    have a := capT 0 x hx
    exact Nat.le_trans a (fPlus_mono_idx fZero_props h _ (by unfold scale;omega))
  | succ i ih =>
    have g := ih (T (i+1) x) (by omega) (Nat.le_trans (by omega) (gain _ _))
    have e := Nat.le_trans (capT (i+1) x hx) (fPlus_mono_idx fZero_props h _ (by unfold scale;omega))
    rw [iter_add _ (i+1) 1]
    exact Nat.le_trans g (iter_mono_arg _ p.mono _ e)

def shift12 (p : Nat) := p+12
theorem capZ (p : Nat) (hp : 2≤p) : shift12 (Z p) ≤ H (shift12 p) := by
  have t := zGain p
  have a : shift12 (Z p) ≤ scale (G p 2) := by change Z p+12 ≤ 2*Z p+8;omega
  have g := capG p (p+1) 2 (Nat.le_refl _) (by decide)
  have q := fFin_props (p+1)
  have e := iter_mono_arg _ q.mono (p+1) (show scale 2≤shift12 p by unfold scale shift12;omega)
  have d := iter_mono_steps _ q.ge_self (show p+1≤shift12 p by unfold shift12;omega) (shift12 p)
  have b : fFin (p+2) (shift12 p) ≤ H (shift12 p) :=
    fPlus_mono_idx fZero_props (show p+2≤shift12 p by unfold shift12;omega)
      _ (by unfold shift12;omega)
  exact Nat.le_trans a (Nat.le_trans g (Nat.le_trans e (Nat.le_trans d b)))

theorem capBatch (k z p : Nat) (hz : 2≤z) (hk : k≤p) (h : shift12 z≤p) :
    shift12 (iter Z k z) ≤ W p := by
  have q := fOmegaMul_props 1 0
  have a := transport q (fun t => Nat.le_trans (Nat.le_add_right t 2) (zGain t)) capZ k z p hz h
  exact Nat.le_trans a (iter_mono_steps _ q.ge_self hk p)

end BB.Cross
