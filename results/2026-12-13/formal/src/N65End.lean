import N65Link
namespace BB.Cut.Split
open Compressed66 (score count countRep blankScoreLeTime)
open Route (Width)
namespace N65B
def last (i : Nat) := mkCfgR none [1,4,2,4] (rep i 1 [])
theorem finish (i : Nat) :
    Reaches machine (Mix.terminal labels (ink 2) [4] i) (last i) 4 := by cases i <;> rfl
theorem points (i : Nat) : score (last i)=i+4 := by
  cases i with
  | zero => rfl
  | succ i =>
    change 4+1+count (rep i 1 [])=i+1+4
    rw [countRep (s:=1) (by decide)]
    simp [count];omega
theorem conditional {y} (w : Width 9 y) :
    ValidTM 6 5 machine ∧ defined=30 ∧ work=29 ∧ Reaches machine initConfig enter 2474 ∧
    ∃ i n,y=i+2 ∧ Reaches machine initConfig (last i) (2474+n+4) ∧
      HaltsIn machine initConfig (2474+n+4) ∧ score (last i)=y+2 ∧ y+2≤2474+n+4 := by
  obtain ⟨_,z,p,rfl⟩ := w
  obtain ⟨i,rfl,n,r⟩ := stepsPath core (l:=[4]) (by decide) (fromWidth p) starts
  have a := reaches_trans (reaches_trans boot r) (finish i)
  exact ⟨budget.1,budget.2.1,budget.2.2,boot,i,n,rfl,a,⟨_,a,by cases i <;> rfl⟩,points _,
      Nat.le_trans (Nat.le_of_eq (points i).symm) (blankScoreLeTime a)⟩

end N65B
end BB.Cut.Split
#print axioms BB.Cut.Split.N65B.conditional
