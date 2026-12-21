import N56B
namespace BB.Cut.Mix.N56B
open Compressed66 (score count countRep blankScoreLeTime)

theorem rise (l : T) (k : Nat) : Reaches machine (R 4 l (5::rep k 1 []))
    (R 4 (rep k 3 l) [5]) (3*k) := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    have a : Reaches machine (R 4 l (5::rep (k+1) 1 []))
        (R 4 (3::l) (5::rep k 1 [])) 3 := by cases l <;> rfl
    have b := ih (3::l)
    rw [rep_snoc_one] at b
    rw [show 3*(k+1)=3+3*k by omega]
    exact reaches_trans a b

theorem fall (l : T) (k n : Nat) : Reaches machine (L 4 (rep k 3 l) (rep n 1 []))
    (L 4 l (rep (k+n) 1 [])) k := by
  induction k generalizing n with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    have a : Reaches machine (L 4 (rep (k+1) 3 l) (rep n 1 []))
        (L 4 (rep k 3 l) (rep (n+1) 1 [])) 1 := by cases k <;> cases l <;> rfl
    rw [show k+1+n=k+(n+1) by omega]
    exact (show Reaches machine _ _ (k+1) from by
      have z := reaches_trans a (ih (n+1))
      rw [Nat.add_comm 1] at z
      exact z)

theorem pass (l : T) (ne : l≠[]) (k : Nat) :
    Reaches machine (R 4 l (5::rep k 1 []))
      (L 4 l (rep (k+3) 1 [])) (4*k+11) := by
  have sealedEnd (u : T) (nu : u≠[]) : Reaches machine (R 4 u [5]) (L 4 u (rep 3 1 [])) 11 := by
    cases u <;> first | contradiction | rfl
  have h : rep k 3 l≠[] := by cases k <;> first | exact ne | simp [rep]
  rw [show 4*k+11=3*k+11+k by omega]
  exact reaches_trans (reaches_trans (rise l k) (sealedEnd _ h)) (fall l k 3)

def last (k : Nat) := mkCfgR none [1,2] (rep (k+5) 1 [])
theorem finish (i : Nat) :
    Reaches machine (terminal labels dye [2] i) (last (i+1)) (8*(i+1)+32) := by
  have a : Reaches machine (terminal labels dye [2] i) (R 4 [5,2,2] (5::rep i 1 [])) 5 := by rfl
  have b := pass [5,2,2] (by decide) i
  have c := pass [2,2] (by decide) (i+3)
  have e : Reaches machine (L 4 [2,2] (rep (i+3+3) 1 [])) (last (i+1)) 1 := by rfl
  rw [show 8*(i+1)+32=5+(4*i+11)+(4*(i+3)+11)+1 by omega]
  exact reaches_trans (reaches_trans (reaches_trans a b) c) e

theorem points (k : Nat) : score (last k)=k+7 := by
  change 2+1+count (rep (k+4) 1 [])=k+7
  rw [countRep (s:=1) (by decide)]
  simp [count]; omega

theorem conditional {z : Nat} (p : Path word 0 z) :
    ValidTM 5 6 machine ∧ defined=30 ∧ work=29 ∧
    ∃ n, Reaches machine initConfig (last z) (866+n+(8*z+32)) ∧
      HaltsIn machine initConfig (866+n+(8*z+32)) ∧ score (last z)=z+7 ∧ z+7≤866+n+(8*z+32) := by
  obtain ⟨i,rfl,n,r⟩ := stepsPath core bright (l:=[2]) (by decide) p starts
  have a := reaches_trans (reaches_trans boot r) (finish i)
  exact ⟨budget.1,budget.2.1,budget.2.2,n,a,⟨_,a,rfl⟩,points _,
      Nat.le_trans (Nat.le_of_eq (points _).symm) (blankScoreLeTime a)⟩

end BB.Cut.Mix.N56B
