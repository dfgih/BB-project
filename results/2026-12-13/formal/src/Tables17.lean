import Rows17
namespace BB.Seventeen
open Pairs.Instr (total)
def Budget (tm : TM) (s n : Nat) :=
  ValidTM s 6 tm ∧
  total ((List.range s).map fun q => total ((List.range 6).map fun x => if (tm q x).isSome then 1 else 0))=n ∧
  ∀ q x a, tm q x=some a → a.next≠none

def checked (s : Nat) (a : Option Action) : Bool :=
  match a with
  | none => true
  | some d => match d.next with
    | none => false
    | some q => decide (d.write<6 ∧ q<s)

theorem certify {s n : Nat} {tm : TM}
    (inside : ∀ q x,q<s → x<6 → checked s (tm q x)=true)
    (outside : ∀ q x,s≤q ∨ 6≤x → tm q x=none)
    (slots : total ((List.range s).map fun q => total ((List.range 6).map fun x => if (tm q x).isSome then 1 else 0))=n) :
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
    by_cases p : s≤q ∨ 6≤x
    · rw [outside q x p] at e;contradiction
    have h := inside q x (by omega) (by omega)
    rw [e] at h
    intro f
    simp [checked,f] at h

private theorem six (x : Nat) (hx : x<6) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 := by omega
private theorem five (x : Nat) (hx : x<5) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega

/- 4RC3LB---2RA4LB---_1LC3RB1LC2RA3LE---_3RB1LB3LC2RC4LC2RD_---3RD---4LC------_5RB------1LE------ -/
def t19 : TM
  | 0, 0 => some ⟨4,Dir.R,some 2⟩
  | 0, 1 => some ⟨3,Dir.L,some 1⟩
  | 0, 3 => some ⟨2,Dir.R,some 0⟩
  | 0, 4 => some ⟨4,Dir.L,some 1⟩
  | 1, 0 => some ⟨1,Dir.L,some 2⟩
  | 1, 1 => some ⟨3,Dir.R,some 1⟩
  | 1, 2 => some ⟨1,Dir.L,some 2⟩
  | 1, 3 => some ⟨2,Dir.R,some 0⟩
  | 1, 4 => some ⟨3,Dir.L,some 4⟩
  | 2, 0 => some ⟨3,Dir.R,some 1⟩
  | 2, 1 => some ⟨1,Dir.L,some 1⟩
  | 2, 2 => some ⟨3,Dir.L,some 2⟩
  | 2, 3 => some ⟨2,Dir.R,some 2⟩
  | 2, 4 => some ⟨4,Dir.L,some 2⟩
  | 2, 5 => some ⟨2,Dir.R,some 3⟩
  | 3, 1 => some ⟨3,Dir.R,some 3⟩
  | 3, 3 => some ⟨4,Dir.L,some 2⟩
  | 4, 0 => some ⟨5,Dir.R,some 1⟩
  | 4, 3 => some ⟨1,Dir.L,some 4⟩
  | _,_ => none
theorem budget19 : Budget t19 5 19 := by
  apply certify _ _ rfl
  · intro q x hq hx
    rcases five q hq with rfl|rfl|rfl|rfl|rfl <;>
      rcases six x hx with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro q x h
    by_cases hq : q<5
    · obtain ⟨z,rfl⟩ : ∃ z,x=z+6 := ⟨x-6,by omega⟩
      rcases five q hq with rfl|rfl|rfl|rfl|rfl <;> rfl
    · obtain ⟨z,rfl⟩ : ∃ z,q=z+5 := ⟨q-5,by omega⟩
      rfl
theorem core19 : Core t19 := by constructor <;> rfl
theorem start19 : Reaches t19 initConfig (X 1 0 0 [1,1]) 13 := by rfl
end BB.Seventeen
