import P57Path
namespace BB.Cut.P57B
open Compressed66 (score count countRep blankScoreLeTime)
def last (i : Nat) := mkCfgR none [1,1] (1::2::rep i 1 [])
theorem finish (i : Nat) :
    Reaches machine (Shift.terminal labels (dye 0) i) (last i) 14 := by rfl
theorem points (i : Nat) : score (last i)=i+4 := by
  change 2+1+(1+count (rep i 1 []))=i+4
  rw [countRep (s:=1) (by decide)]
  simp [count];omega

theorem conditional {z : Nat} (p : Path word 0 z) :
    ValidTM 5 7 machine ∧ defined=34 ∧ work=33 ∧
    Pairs.Run machine initConfig enter ∧
    ∃ i m n,z=i+1 ∧ Reaches machine initConfig (last i) (m+n+14) ∧
      HaltsIn machine initConfig (m+n+14) ∧
      score (last i)=z+3 ∧ z+3≤m+n+14 := by
  obtain ⟨i,rfl,n,r⟩ := Shift.runPath core (bright 0) p starts
  obtain ⟨m,t⟩ := second
  have a := reaches_trans (reaches_trans t r) (finish i)
  exact ⟨budget.1,budget.2.1,budget.2.2,second,i,m,n,rfl,a,⟨_,a,rfl⟩,points _,
      Nat.le_trans (Nat.le_of_eq (points i).symm) (blankScoreLeTime a)⟩

end BB.Cut.P57B
