import Wide23
namespace BB.Seventeen.Three.W23
theorem boost : G 34 arg≤fall Y 35 1 := by
  have d : arg≤Y 34 1 := seedY 33
  have a := Nat.le_trans ((fOmegaMul_props 1 34).mono _ _ d) (yb 34 _)
  have c := Nat.le_trans a (termY 34)
  have e (x : Nat) : x≤fall Y 34 x := Nat.le_trans (Nat.le_add_right _ _) (fallBase yg1 _ _)
  rw [show 34+1=35 by decide] at c
  rw [fall]
  exact Nat.le_trans c (e (Y 35 1))

theorem cap : Bnd (fall Y 35 1)≤G 35 16 := by
  have p : FGHProps (G 34) := fOmegaMul_props 1 34
  have d (x : Nat) : G 35 x=iter (G 34) x x := rfl
  have e := capStart 33
  rw [show 33+2=35 by decide,show 33+1=34 by decide] at e
  rw [d]
  exact Nat.le_trans e (iter_mono_steps _ p.ge_self (by decide : 6≤16) 16)

theorem join23 (m lo hi : Nat) (h : Budget machine 5 23 ∧ Result machine (out m))
    (a : 16≤lo) (b : lo≤m) (c : Bnd m≤hi) : Window machine 23 (2*m+6) lo hi := by
  unfold Bnd at c
  exact join (k:=2*m+5) h a (by omega) (by omega)

theorem win23 : Window machine 23 (2*fall Y 35 1+6) (G 34 arg) (G 35 16) :=
  join23 (fall Y 35 1) (G 34 arg) (G 35 16) accepted
    (Nat.le_trans argSize ((fOmegaMul_props 1 34).ge_self _)) boost cap

end BB.Seventeen.Three.W23
#print axioms BB.Seventeen.Three.W23.win23
