import Pairs

namespace BB.Dyck
abbrev A := 1
abbrev B := 2
abbrev C := 3
abbrev D := 0
abbrev E := 4
abbrev W := List Bool
abbrev Tape := List Nat
abbrev R := Pairs.right
abbrev L := Pairs.left
abbrev Run := Pairs.Run

/- Physical table 3LE4LE5LA3LE4RA5RA_4RD1RZ0LD1LB2RA3RC_5LE5LE5LD3LE4RC5RC_3RA1RA4RC2LD4LD5LD_5RE1RB2RB3RB4LE5LE -/
def machine : TM
  | 0, 0 => some ⟨3, Dir.L, some 4⟩
  | 0, 1 => some ⟨4, Dir.L, some 4⟩
  | 0, 2 => some ⟨5, Dir.L, some 0⟩
  | 0, 3 => some ⟨3, Dir.L, some 4⟩
  | 0, 4 => some ⟨4, Dir.R, some 0⟩
  | 0, 5 => some ⟨5, Dir.R, some 0⟩
  | 1, 0 => some ⟨4, Dir.R, some 3⟩
  | 1, 1 => some ⟨1, Dir.R, none⟩
  | 1, 2 => some ⟨0, Dir.L, some 3⟩
  | 1, 3 => some ⟨1, Dir.L, some 1⟩
  | 1, 4 => some ⟨2, Dir.R, some 0⟩
  | 1, 5 => some ⟨3, Dir.R, some 2⟩
  | 2, 0 => some ⟨5, Dir.L, some 4⟩
  | 2, 1 => some ⟨5, Dir.L, some 4⟩
  | 2, 2 => some ⟨5, Dir.L, some 3⟩
  | 2, 3 => some ⟨3, Dir.L, some 4⟩
  | 2, 4 => some ⟨4, Dir.R, some 2⟩
  | 2, 5 => some ⟨5, Dir.R, some 2⟩
  | 3, 0 => some ⟨3, Dir.R, some 0⟩
  | 3, 1 => some ⟨1, Dir.R, some 0⟩
  | 3, 2 => some ⟨4, Dir.R, some 2⟩
  | 3, 3 => some ⟨2, Dir.L, some 3⟩
  | 3, 4 => some ⟨4, Dir.L, some 3⟩
  | 3, 5 => some ⟨5, Dir.L, some 3⟩
  | 4, 0 => some ⟨5, Dir.R, some 4⟩
  | 4, 1 => some ⟨1, Dir.R, some 1⟩
  | 4, 2 => some ⟨2, Dir.R, some 1⟩
  | 4, 3 => some ⟨3, Dir.R, some 1⟩
  | 4, 4 => some ⟨4, Dir.L, some 4⟩
  | 4, 5 => some ⟨5, Dir.L, some 4⟩
  | _, _ => none
structure Core (tm : TM) : Prop where
  D0 : tm D 0 = some ⟨3, Dir.L, some E⟩
  D1 : tm D 1 = some ⟨4, Dir.L, some E⟩
  D3 : tm D 3 = some ⟨3, Dir.L, some E⟩
  D4 : tm D 4 = some ⟨4, Dir.R, some D⟩
  D5 : tm D 5 = some ⟨5, Dir.R, some D⟩
  A1 : tm A 1 = some ⟨1, Dir.R, none⟩
  A2 : tm A 2 = some ⟨0, Dir.L, some C⟩
  A3 : tm A 3 = some ⟨1, Dir.L, some A⟩
  A4 : tm A 4 = some ⟨2, Dir.R, some D⟩
  A5 : tm A 5 = some ⟨3, Dir.R, some B⟩
  B0 : tm B 0 = some ⟨5, Dir.L, some E⟩
  B1 : tm B 1 = some ⟨5, Dir.L, some E⟩
  B2 : tm B 2 = some ⟨5, Dir.L, some C⟩
  B3 : tm B 3 = some ⟨3, Dir.L, some E⟩
  B4 : tm B 4 = some ⟨4, Dir.R, some B⟩
  B5 : tm B 5 = some ⟨5, Dir.R, some B⟩
  C1 : tm C 1 = some ⟨1, Dir.R, some D⟩
  C2 : tm C 2 = some ⟨4, Dir.R, some B⟩
  C3 : tm C 3 = some ⟨2, Dir.L, some C⟩
  C4 : tm C 4 = some ⟨4, Dir.L, some C⟩
  C5 : tm C 5 = some ⟨5, Dir.L, some C⟩
  E1 : tm E 1 = some ⟨1, Dir.R, some A⟩
  E2 : tm E 2 = some ⟨2, Dir.R, some A⟩
  E3 : tm E 3 = some ⟨3, Dir.R, some A⟩
  E4 : tm E 4 = some ⟨4, Dir.L, some E⟩
  E5 : tm E 5 = some ⟨5, Dir.L, some E⟩

theorem core : Core machine := by constructor <;> rfl

theorem valid : ValidTM 5 6 machine := by
  have small : ∀ q, q<5 → q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 := by intros; omega
  constructor
  · intro q x hq hx
    have sx : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 := by omega
    rcases small q hq with rfl|rfl|rfl|rfl|rfl <;>
      rcases sx with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [machine]
  · intro q x h
    by_cases hq : q<5
    · obtain ⟨z,rfl⟩ : ∃ z,x=z+6 := ⟨x-6,by omega⟩
      rcases small q hq with rfl|rfl|rfl|rfl|rfl <;> rfl
    · obtain ⟨z,rfl⟩ : ∃ z,q=z+5 := ⟨q-5,by omega⟩
      rfl

def sym (x : Bool) : Nat := if x then 2 else 3
def mark (x : Bool) : Nat := if x then 4 else 5
def push (l : Tape) (u : W) := u.reverse.map sym ++ l
def queue (u : W) (r : Tape) := u.map mark ++ r
def edge (l : Tape) (u : W) (k : Nat) := L A (push (1::l) u) (rep (k+1) 1 [])

theorem push_app (l : Tape) (u v : W) : push l (u++v) = push (push l u) v := by
  simp [push,List.reverse_append,List.append_assoc]
theorem push_one (l : Tape) (x : Bool) : push l [x] = sym x::l := rfl
theorem push_nil (l : Tape) : push l [] = l := rfl
theorem queue_app (u v : W) (r : Tape) : queue (u++v) r = queue u (queue v r) := by
  simp [queue,List.append_assoc]
theorem queue_cons (x : Bool) (u : W) (r : Tape) : queue (x::u) r = mark x::queue u r := rfl
theorem queue_nil (r : Tape) : queue [] r = r := rfl

end BB.Dyck
