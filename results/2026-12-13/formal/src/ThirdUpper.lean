import ThirdBounds
namespace BB.Seventeen.Three
open Cross (arrow)
theorem shortcut {b : Nat → Nat} {f : Nat → Nat → Nat} (p : FGHProps b)
    (hk : ∀ k m, Bnd (f k m)≤fPlus b k (Bnd m))
    (inc : ∀ k m, m+1≤f k m) (size : ∀ k, k+1≤f k 1)
    (k j : Nat) (e : Bnd (f (k+2) 1)≤iter (fPlus b (k+1)) j 16) :
    Bnd (fall f (k+2) 1)≤iter (fPlus b (k+1)) (j+2) 16 := by
  let x := f (k+2) 1
  let y := f (k+1) x
  let g := fPlus b (k+1)
  have a := capFall (f:=f) (fPlus_props p k) k y fun i z v =>
    Nat.le_trans (hk (i+1) z) (fPlus_mono_idx p v _ (pos _))
  have xg : k+2+1≤x := size _
  have yg : x+1≤y := inc _ _
  have q : Bnd (fall f k y) ≤ g (Bnd y) :=
    Nat.le_trans a (iter_mono_steps _ (fPlus_props p k).ge_self (by have := ge y;omega : k≤Bnd y) _)
  have p' : FGHProps g := fPlus_props p (k+1)
  have w : Bnd y ≤ g (iter g j 16) := Nat.le_trans (hk _ _) (p'.mono _ _ e)
  exact Nat.le_trans q (p'.mono _ _ w)

theorem capEnd (k : Nat) : Bnd (fall Z (k+2) 1) ≤ iter (G2 (k+1)) 7 16 := by
  have a : Bnd (Z (k+2) 1) ≤ iter (G2 (k+1)) 5 16 :=
    liftIter (fOmegaMul_props 2 (k+1)) (capZ (k+1)) 5 1
  exact shortcut (fOmegaMul_props 2 0) capZ zg rootZ k 5 a

theorem narrow (k : Nat) (h : 16≤k) : 2*fall Z k 1+6 < J k := by
  obtain ⟨i,rfl⟩ : ∃ i,k=i+2 := ⟨k-2,by omega⟩
  have p : FGHProps (G2 (i+1)) := fOmegaMul_props 2 (i+1)
  have b := iter_mono_arg _ p.mono 7 h
  have d := iter_mono_steps _ p.ge_self (show 7≤i+2 by omega) (i+2)
  have e (x : Nat) : 2*x+6<Bnd x := by unfold Bnd;omega
  exact Nat.lt_of_lt_of_le (e _) (Nat.le_trans (capEnd i) (Nat.le_trans b d))

theorem capStart (k : Nat) : Bnd (fall Y (k+2) 1) ≤ iter (G (k+1)) 6 16 := by
  have a : Bnd (Y (k+2) 1) ≤ iter (G (k+1)) 4 16 :=
    liftIter (fOmegaMul_props 1 (k+1)) (capY (k+1)) 4 1
  exact shortcut (fOmegaMul_props 1 0) capY yg1 rootY k 4 a

end BB.Seventeen.Three
