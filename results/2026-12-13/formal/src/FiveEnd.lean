import FiveBack
import FiveMod
namespace BB.TwentyTwo.Third
open Pairs.Instr (total Stops stopOfRun)
open Compressed66 (score count countRep)
/- 2RC1LB1RA---2LB_3RE4LC4LB------_2RE2LC1RC1RD4LB_---2LF1LC---1RD_1LD2LB1RA3RE2RE_3LB4LF--------- -/
def machine : TM
  | 0, 0 => some ⟨2,Dir.R,some 2⟩
  | 0, 1 => some ⟨1,Dir.L,some 1⟩
  | 0, 2 => some ⟨1,Dir.R,some 0⟩
  | 0, 4 => some ⟨2,Dir.L,some 1⟩
  | 1, 0 => some ⟨3,Dir.R,some 4⟩
  | 1, 1 => some ⟨4,Dir.L,some 2⟩
  | 1, 2 => some ⟨4,Dir.L,some 1⟩
  | 2, 0 => some ⟨2,Dir.R,some 4⟩
  | 2, 1 => some ⟨2,Dir.L,some 2⟩
  | 2, 2 => some ⟨1,Dir.R,some 2⟩
  | 2, 3 => some ⟨1,Dir.R,some 3⟩
  | 2, 4 => some ⟨4,Dir.L,some 1⟩
  | 3, 1 => some ⟨2,Dir.L,some 5⟩
  | 3, 2 => some ⟨1,Dir.L,some 2⟩
  | 3, 4 => some ⟨1,Dir.R,some 3⟩
  | 4, 0 => some ⟨1,Dir.L,some 3⟩
  | 4, 1 => some ⟨2,Dir.L,some 1⟩
  | 4, 2 => some ⟨1,Dir.R,some 0⟩
  | 4, 3 => some ⟨3,Dir.R,some 4⟩
  | 4, 4 => some ⟨2,Dir.R,some 4⟩
  | 5, 0 => some ⟨3,Dir.L,some 1⟩
  | 5, 1 => some ⟨4,Dir.L,some 5⟩
  | _, _ => none
theorem budget : Budget machine 6 22 := by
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

theorem core : More machine := by constructor <;> first | rfl | constructor <;> rfl
def s (x : Nat) := (x+2)/3
def result (x : Nat) := fall Z (5*s x+2) 5
def Vout := result M
set_option maxRecDepth 42000
theorem boot : Reaches machine initConfig cold 418 := by rfl
theorem turn : Reaches machine cold start 38 := by rfl
theorem loaded : Reaches machine initConfig start 456 := reaches_trans boot turn

theorem points (m : Nat) : score (endF m [])=m+4 := by
  change 0+1+count (rep (m+2) 4 [2])=m+4
  rw [countRep (s:=4) (by decide)]
  simp [count]
  omega

theorem feedback (x : Nat) (g : Good x) :
    Pairs.Run machine (X 2 0 (x+2) []) (X 2 (5*((x+2)/3)+2) 5 [1]) := by
  have e := g.2
  rw [show x+2=3*(x/3)+3 by omega,show (3*(x/3)+3)/3=x/3+1 by omega]
  exact bridge core _

theorem suffix (x : Nat) (g : Good x) :
    Pairs.Run machine (X 2 0 (x+2) []) (endF (result x) []) :=
  (feedback x g).trans (last core (5*((x+2)/3)+2) 5 [])

theorem full : Pairs.Run machine start (endF Vout []) :=
  (rise core 21 3 []).trans (suffix (fall Y 21 3) goodM)

theorem final {m : Nat} (h : Pairs.Run machine start (endF m [])) :
    ∃ t, Stops machine (456+t) (endF m []) ∧ score (endF m [])=m+4 ∧ m+4≤456+t := by
  obtain ⟨t,r⟩ := h
  have z := stopOfRun (reaches_trans loaded r) (by exact nofun) rfl
  exact ⟨t,z.1,points m,Nat.le_trans (Nat.le_of_eq (points m).symm) z.2⟩

theorem accepted : Budget machine 6 22 ∧ Reaches machine initConfig cold 418 ∧
    Reaches machine cold start 38 ∧ Good M ∧
    ∃ t, Stops machine (456+t) (endF Vout []) ∧ score (endF Vout [])=Vout+4 ∧ Vout+4≤456+t :=
  ⟨budget,boot,turn,goodM,final full⟩

end BB.TwentyTwo.Third
#print axioms BB.TwentyTwo.Third.accepted
