import CrossGrowth
import CrossMachine
namespace BB.Cross
open Compressed66
open Pairs (gainIter twiceIter)
theorem nMin : 7≤n := by
  have e := arrowPos 11 5 (by decide)
  exact Nat.le_trans (Nat.add_le_add_right e 6)
    (iter_ge_add_pos H (fOmegaMul_props 1 0).gt_pos 6 (arrow 11 5) e)

theorem twiceF (p u : Nat) (hu : 1≤u) (hp : 2*u≤p) : 2*W u≤F p := by
  have g := gainIter zGain u 5
  have t := twiceIter (fOmegaMul_props 1 0) twiceZ u _ u hu (show 2*u ≤ iter Z u 5 by omega)
  rw [←iter_add] at t
  exact Nat.le_trans t (iter_mono_steps Z (fun x => Nat.le_trans (by omega) (zGain x))
    (show u+u≤p+2 by omega) 5)

theorem liftH (u b p j : Nat) (hu : 1≤u) (hn : b≤iter H 7 u)
    (hp : 2*u≤Z p) (hj : 9≤j) : 2*b+2 ≤ iter Z j p := by
  have e := twiceIter (fOmegaMul_props 1 0) twiceZ 7 (Z p) u hu hp
  have a : 2*b ≤ iter Z 8 p := by
    have d := Nat.le_trans (Nat.mul_le_mul_left 2 hn) e
    exact Nat.le_trans d (Nat.le_of_eq (iter_add Z 7 1 p).symm)
  have r := Nat.le_trans (Nat.add_le_add_right a 2) (zGain (iter Z 8 p))
  exact Nat.le_trans r (iter_mono_steps Z (fun x => Nat.le_trans (by omega) (zGain x)) hj p)
theorem bigF (p : Nat) (h : 119≤p) : 2*n+2 ≤ F p :=
  liftH 28 n 5 (p+2) (by decide) nBound
    (Nat.le_trans (show 2*28≤119 by decide) (zHigh 5 (by decide))) (by omega)

theorem large (x : Nat) (h : 2≤x) : 119≤iter Z 2 x :=
  zHigh (Z x) (Nat.le_trans (show 2≤119 by decide) (zHigh x h))
theorem vHigh : 119≤v := zHigh 14 (by decide)
theorem aHigh : 119≤a := large 5 (by decide)
theorem reserve : 2*n+2≤m := bigF a aHigh

theorem bound (j x : Nat) (hj : 2*n+2 ≤ j) (hx : 119≤x) :
    2*fOmegaMul 1 2 n ≤ 2*iter W (j-2) n ∧ 2*iter W (j-2) n≤iter F (j-1) x := by
  constructor
  · exact Nat.mul_le_mul_left 2 (iter_mono_steps W (fOmegaMul_props 1 1).ge_self
      (show n≤j-2 by omega) n)
  · have g := bigF x hx
    have e := twiceIter (fOmegaMul_props 1 1) twiceF (j-2) (F x) n
      (Nat.le_trans (show 1≤7 by decide) nMin) (Nat.le_trans (Nat.le_add_right _ 2) g)
    rw [show j-1=j-2+1 by omega,iter_add F (j-2) 1]
    exact e

theorem growth : 2*fOmegaMul 1 2 n ≤ 2*iter W (m-2) n ∧ 2*iter W (m-2) n ≤ V :=
  bound m v reserve vHigh

theorem accepted : ValidTM 4 5 machine ∧ 2*n+2≤m ∧
    2*fOmegaMul 1 2 n ≤ 2*iter W (m-2) n ∧ 2*iter W (m-2) n ≤ V ∧
    ∃ t,Reaches machine initConfig (final V) t ∧ HaltsIn machine initConfig t ∧
      score (final V)=V+2 ∧ V+2≤t :=
  ⟨valid,reserve,growth.1,growth.2,stops⟩

end BB.Cross
