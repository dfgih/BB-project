import TripleRows
namespace BB.Triple
open Pairs.Instr (total Stops stopOfRun)
open Compressed66 (score count countRep)
open TwentyTwo (P Y fall seed Budget certify checked)
open TwentyTwo.Third (Z)
/- 3RE---4LA2LD---_3RA4LC---------_2RE2LC1RC1RD4LB_2LF---0LC---1RD_2LA---1RF---2RE_0LB4LF1RF---2LB -/
def machine : TM
  | 0, 0 => some ⟨3,Dir.R,some 4⟩
  | 0, 2 => some ⟨4,Dir.L,some 0⟩
  | 0, 3 => some ⟨2,Dir.L,some 3⟩
  | 1, 0 => some ⟨3,Dir.R,some 0⟩
  | 1, 1 => some ⟨4,Dir.L,some 2⟩
  | 2, 0 => some ⟨2,Dir.R,some 4⟩
  | 2, 1 => some ⟨2,Dir.L,some 2⟩
  | 2, 2 => some ⟨1,Dir.R,some 2⟩
  | 2, 3 => some ⟨1,Dir.R,some 3⟩
  | 2, 4 => some ⟨4,Dir.L,some 1⟩
  | 3, 0 => some ⟨2,Dir.L,some 5⟩
  | 3, 2 => some ⟨0,Dir.L,some 2⟩
  | 3, 4 => some ⟨1,Dir.R,some 3⟩
  | 4, 0 => some ⟨2,Dir.L,some 0⟩
  | 4, 2 => some ⟨1,Dir.R,some 5⟩
  | 4, 4 => some ⟨2,Dir.R,some 4⟩
  | 5, 0 => some ⟨0,Dir.L,some 1⟩
  | 5, 1 => some ⟨4,Dir.L,some 5⟩
  | 5, 2 => some ⟨1,Dir.R,some 5⟩
  | 5, 4 => some ⟨2,Dir.L,some 1⟩
  | _, _ => none
theorem budget : Budget machine 6 20 := by
  have six (x : Nat) (h : x<6) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 := by omega
  apply certify _ _ rfl
  · intro q x hq hx
    have four : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
    rcases six q hq with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases four with rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro q x h
    by_cases hq : q<6
    · obtain ⟨z,rfl⟩ : ∃ z,x=z+5 := ⟨x-5,by omega⟩
      rcases six q hq with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · obtain ⟨z,rfl⟩ : ∃ z,q=z+6 := ⟨q-6,by omega⟩
      rfl

theorem core : Core machine := by constructor <;> rfl
def start := X 2 2 0 []
def Vout := fall Z 2 0
theorem loaded : Reaches machine initConfig start 10 := by rfl
theorem points (m : Nat) : score (endF m [])=m+4 := by
  change 0+1+count (rep (m+2) 4 [2])=m+4
  rw [countRep (s:=4) (by decide)]
  simp [count]
  omega

theorem full : Pairs.Run machine start (endF Vout []) := last core 2 0 []
theorem final {m : Nat} (h : Pairs.Run machine start (endF m [])) :
    ∃ t, Stops machine (10+t) (endF m []) ∧ score (endF m [])=m+4 ∧ m+4≤10+t := by
  obtain ⟨t,r⟩ := h
  have z := stopOfRun (reaches_trans loaded r) (by exact nofun) rfl
  exact ⟨t,z.1,points m,Nat.le_trans (Nat.le_of_eq (points m).symm) z.2⟩

theorem accepted : Budget machine 6 20 ∧ Reaches machine initConfig start 10 ∧
    ∃ t, Stops machine (10+t) (endF Vout []) ∧ score (endF Vout [])=Vout+4 ∧ Vout+4≤10+t :=
  ⟨budget,loaded,final full⟩

end BB.Triple
#print axioms BB.Triple.accepted
