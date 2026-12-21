import Q22Rows
namespace BB.TwentyTwo
open Pairs.Instr (total Stops stopOfRun)
open Compressed66 (score count countRep)
def Budget (tm : TM) (s n : Nat) :=
  ValidTM s 5 tm ∧
  total ((List.range s).map fun q => total ((List.range 5).map fun x => if (tm q x).isSome then 1 else 0))=n ∧
  ∀ q x a, tm q x=some a → a.next≠none

def checked (s : Nat) (a : Option Action) : Bool :=
  match a with
  | none => true
  | some d => match d.next with
    | none => false
    | some q => decide (d.write<5 ∧ q<s)

theorem certify {s n : Nat} {tm : TM}
    (inside : ∀ q x,q<s → x<5 → checked s (tm q x)=true)
    (outside : ∀ q x,s≤q ∨ 5≤x → tm q x=none)
    (slots : total ((List.range s).map fun q => total ((List.range 5).map fun x => if (tm q x).isSome then 1 else 0))=n) :
    Budget tm s n := by
  refine ⟨⟨?_,outside⟩,slots,?_⟩
  · intro q x p r
    have h := inside q x p r
    cases e : tm q x with
    | none => trivial
    | some d =>
      rw [e] at h
      cases f : d.next <;> simp [checked,f] at h ⊢
      exact h
  · intro q x a e
    by_cases p : s≤q ∨ 5≤x
    · rw [outside q x p] at e;contradiction
    have h := inside q x (by omega) (by omega)
    rw [e] at h
    intro f
    simp [checked,f] at h

/- 2RC1LB1RA---2LB_3RE4LC4LB------_2RE2LC1RC1RD4LB_------1LC---1RD_1LD2LB1RA---2RE -/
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
  | 3, 2 => some ⟨1,Dir.L,some 2⟩
  | 3, 4 => some ⟨1,Dir.R,some 3⟩
  | 4, 0 => some ⟨1,Dir.L,some 3⟩
  | 4, 1 => some ⟨2,Dir.L,some 1⟩
  | 4, 2 => some ⟨1,Dir.R,some 0⟩
  | 4, 4 => some ⟨2,Dir.R,some 4⟩
  | _, _ => none
theorem budget : Budget machine 5 18 := by
  have six (x : Nat) (h : x<5) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
  apply certify _ _ rfl
  · intro q x hq hx
    have four : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
    rcases six q hq with rfl|rfl|rfl|rfl|rfl <;>
      rcases four with rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro q x h
    by_cases hq : q<5
    · obtain ⟨z,rfl⟩ : ∃ z,x=z+5 := ⟨x-5,by omega⟩
      rcases six q hq with rfl|rfl|rfl|rfl|rfl <;> rfl
    · obtain ⟨z,rfl⟩ : ∃ z,q=z+5 := ⟨q-5,by omega⟩
      rfl

theorem core : Core machine := by constructor <;> rfl
def cold := X 0 0 1 (1::rep 21 2 [1])
def start := X 1 21 3 [1]
def M := fall Y 21 3

set_option maxRecDepth 42000
theorem boot : Reaches machine initConfig cold 418 := by rfl
theorem turn : Reaches machine cold start 38 := by rfl
theorem loaded : Reaches machine initConfig start 456 := reaches_trans boot turn

theorem points (m : Nat) : score (endD m [])=m+3 := by
  change count (rep (m+2) 1 [])+1+0=m+3
  rw [countRep (s:=1) (by decide)]
  simp [count]

theorem final {m : Nat} (h : Pairs.Run machine start (endD m [])) :
    ∃ t, Stops machine (456+t) (endD m []) ∧ score (endD m [])=m+3 ∧ m+3≤456+t := by
  obtain ⟨t,r⟩ := h
  have z := stopOfRun (reaches_trans loaded r) (by exact nofun) rfl
  exact ⟨t,z.1,points m,Nat.le_trans (Nat.le_of_eq (points m).symm) z.2⟩

theorem accepted : Budget machine 5 18 ∧ Reaches machine initConfig cold 418 ∧
    Reaches machine cold start 38 ∧
    ∃ t, Stops machine (456+t) (endD M []) ∧ score (endD M [])=M+3 ∧ M+3≤456+t :=
  ⟨budget,boot,turn,final (m:=M) (finish core 21 3 [])⟩

end BB.TwentyTwo
#print axioms BB.TwentyTwo.accepted
