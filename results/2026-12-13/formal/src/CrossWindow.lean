import CrossUpper
namespace BB.Cross
open Compressed66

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

theorem arrowFive (j : Nat) : 32 ≤ arrow (j+1) 5 := by
  have r (n : Nat) : 2^n ≤ iter (arrow j) n 1 := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 ih) (arrowDouble j _)
  exact r 5

theorem cmp (k x i y : Nat) (h : 2≤x) (e : shift12 x≤y) (p : k≤i) :
    shift12 (iter Z k x) ≤ iter H i y := by
  have r := fOmegaMul_props 1 0
  exact Nat.le_trans (transport r (fun t => Nat.le_trans (Nat.le_add_right t 2) (zGain t))
    capZ k x y h e) (iter_mono_steps H r.ge_self p y)

theorem capA : shift12 a ≤ n :=
  cmp 2 5 6 (arrow 11 5) (by decide) (Nat.le_trans (by decide) (arrowFive 10)) (by decide)
theorem carryOne (z x : Nat) (h : shift12 z≤x) (hz : 2≤z) :
    shift12 (Z z) ≤ iter H 6 x := cmp 1 z 6 x hz h (by decide)
theorem capV0 : shift12 v ≤ n :=
  carryOne 14 _ (Nat.le_trans (by decide) (arrowFive 10)) (by decide)

theorem capRun (p j y : Nat) (hp : 5≤p) (hy : shift12 p≤y) :
    shift12 (iter F j p) ≤ iter W j y := by
  have g (x : Nat) : x ≤ F x := Nat.le_trans (by omega) (Pairs.gainIter zGain (x+2) 5)
  have t (x : Nat) (h : 5≤x) : shift12 (F x) ≤ W (shift12 x) :=
    capBatch (x+2) 5 (shift12 x) (by decide) (by unfold shift12; omega) (by unfold shift12; omega)
  exact transport (fOmegaMul_props 1 1) g t j p y hp hy

theorem capFirst (x y : Nat) (hx : 5≤x) (hy : shift12 x≤y) :
    shift12 (F x) ≤ W y := capRun x 1 y hx hy
theorem topM : shift12 m ≤ W n :=
  capFirst a n (Nat.le_trans (by decide) aHigh) capA
theorem topV : shift12 V ≤ iter W (m-1) n :=
  capRun v (m-1) n (Nat.le_trans (by decide) vHigh) capV0

theorem scoreUpper : m < W n ∧ score (final V)<iter W (m-1) n := by
  have aux (x y : Nat) (h : shift12 x≤y) : x<y ∧ x+2<y := by unfold shift12 at h; omega
  rw [points]
  exact ⟨(aux _ _ topM).1,(aux _ _ topV).2⟩

end BB.Cross
