import Pairs
namespace BB.Cross
open Pairs (Run east west forward backward stay)
abbrev Word := List Nat
abbrev A := 3
abbrev B := 1
abbrev C := 2
abbrev D := 0
abbrev R := Pairs.right
abbrev L := Pairs.left
/- 4LD1RZ3LA3LC2LA_2LD4LC1RB3LD1LB_0LD2LC1RC3LC2LB_2RD0LC1RB2RA3RA -/
def machine : TM
  | 0, 0 => some ⟨4,Dir.L,some 3⟩
  | 0, 1 => some ⟨1,Dir.R,none⟩
  | 0, 2 => some ⟨3,Dir.L,some 0⟩
  | 0, 3 => some ⟨3,Dir.L,some 2⟩
  | 0, 4 => some ⟨2,Dir.L,some 0⟩
  | 1, 0 => some ⟨2,Dir.L,some 3⟩
  | 1, 1 => some ⟨4,Dir.L,some 2⟩
  | 1, 2 => some ⟨1,Dir.R,some 1⟩
  | 1, 3 => some ⟨3,Dir.L,some 3⟩
  | 1, 4 => some ⟨1,Dir.L,some 1⟩
  | 2, 0 => some ⟨0,Dir.L,some 3⟩
  | 2, 1 => some ⟨2,Dir.L,some 2⟩
  | 2, 2 => some ⟨1,Dir.R,some 2⟩
  | 2, 3 => some ⟨3,Dir.L,some 2⟩
  | 2, 4 => some ⟨2,Dir.L,some 1⟩
  | 3, 0 => some ⟨2,Dir.R,some 3⟩
  | 3, 1 => some ⟨0,Dir.L,some 2⟩
  | 3, 2 => some ⟨1,Dir.R,some 1⟩
  | 3, 3 => some ⟨2,Dir.R,some 0⟩
  | 3, 4 => some ⟨3,Dir.R,some 0⟩
  | _, _ => none

structure Eight (tm : TM) : Prop where
  A0 : tm A 0 = some ⟨2,Dir.R,some A⟩
  A1 : tm A 1 = some ⟨0,Dir.L,some C⟩
  A2 : tm A 2 = some ⟨1,Dir.R,some B⟩
  B0 : tm B 0 = some ⟨2,Dir.L,some A⟩
  B2 : tm B 2 = some ⟨1,Dir.R,some B⟩
  C0 : tm C 0 = some ⟨0,Dir.L,some A⟩
  C1 : tm C 1 = some ⟨2,Dir.L,some C⟩
  C2 : tm C 2 = some ⟨1,Dir.R,some C⟩

structure Twelve (tm : TM) extends Eight tm : Prop where
  A3 : tm A 3 = some ⟨2,Dir.R,some D⟩
  B3 : tm B 3 = some ⟨3,Dir.L,some A⟩
  C3 : tm C 3 = some ⟨3,Dir.L,some C⟩
  D3 : tm D 3 = some ⟨3,Dir.L,some C⟩
theorem core : Twelve machine := by
  constructor
  · constructor <;> rfl
  all_goals rfl
private theorem small (x : Nat) (h : x<4) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
theorem valid : ValidTM 4 5 machine := by
  constructor
  · intro q x hq hx
    have tiny : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
    rcases small q hq with rfl|rfl|rfl|rfl <;>
      rcases tiny with rfl|rfl|rfl|rfl|rfl <;> simp [machine]
  · intro q x h
    by_cases hq : q<4
    · obtain ⟨z,rfl⟩ : ∃ z,x=z+5 := ⟨x-5,by omega⟩
      rcases small q hq with rfl|rfl|rfl|rfl <;> rfl
    · obtain ⟨z,rfl⟩ : ∃ z,q=z+4 := ⟨q-4,by omega⟩
      rfl

def X (p k : Nat) (u : Word) := R B (rep (k+1) 1 (rep p 2 [])) u
def Y (p : Nat) (u : Word) := R A (rep p 2 []) (3::u)
def T : Nat → Nat → Nat
  | 0,p => p+3
  | k+1,p => iter (T k) (p+1) 2
def G : Nat → Nat → Nat
  | 0,p => T 0 p
  | k+1,p => G k (T (k+1) p)
def Z (p : Nat) := G p 2

variable {tm : TM} (h : Eight tm)
include h
theorem shift (p k x : Nat) (u : Word) :
    Run tm (L A (rep (k+1) 1 (rep p 2 [])) (x::u))
      (R A [2,2] (rep k 2 (rep (p+1) 0 (x::u)))) := by
  induction p generalizing x u with
  | zero =>
    have a := (west h.A1 (rep k 1 []) (x::u)).trans (backward h.C1 k [] (0::x::u))
    have d : Run tm (L C [] (rep k 2 (0::x::u))) (R A [2,2] (rep k 2 (0::x::u))) := by
      cases k <;> exact ⟨3,by simp [L,R,Pairs.left,Pairs.right,mkCfgR,Reaches,steps,step,h.C0,h.A0,cons0,rep]⟩
    exact a.trans d
  | succ p ih =>
    let l := rep p 2 []
    have a := (west h.A1 (rep k 1 (2::l)) (x::u)).trans (backward h.C1 k (2::l) (0::x::u))
    have b := (a.trans (forward h.C2 (k+1) l (0::x::u))).trans (west h.C0 _ _)
    have t := ih 0 (x::u)
    rw [rep_snoc_one] at t
    exact b.trans t

def Call (tm : TM) (k : Nat) := ∀ p u, Run tm (X p k (0::u)) (X (T k p) k u)
omit h in
theorem many {k} (c : Call tm k) (n p : Nat) (u : Word) :
    Run tm (X p k (rep n 0 u)) (X (iter (T k) n p) k u) := by
  induction n generalizing p with
  | zero => exact stay _
  | succ n ih =>
    rw [iter_add]
    exact (c p (rep n 0 u)).trans (ih _)

theorem start (p k : Nat) (u : Word) :
    Run tm (R A (rep p 2 []) (rep (k+1) 2 u)) (X p k u) := by
  have a := forward h.B2 k (1::rep p 2 []) u
  rw [rep_snoc_one] at a
  exact (east h.A2 (rep p 2 []) (rep k 2 u)).trans a

theorem base (p x : Nat) (u : Word) :
    Run tm (L A (1::rep p 2 []) (x::u)) (R A (rep (p+3) 2 []) (x::u)) := by
  have a := forward h.A0 (p+1) [2,2] (x::u)
  rw [rep_snoc_one,rep_snoc_one] at a
  exact (shift h p 0 x u).trans a

theorem reduce {k} (c : Call tm k) (p x : Nat) (u : Word) :
    Run tm (L A (rep (k+2) 1 (rep p 2 [])) (x::u)) (X (T (k+1) p) k (x::u)) :=
  ((shift h p (k+1) x u).trans (start h 2 k (rep (p+1) 0 (x::u)))).trans
    (many c (p+1) 2 (x::u))

theorem calls (k : Nat) : Call tm k := by
  induction k with
  | zero =>
    intro p u
    exact ((west h.B0 (1::rep p 2 []) u).trans (base h p 2 u)).trans (east h.A2 _ _)
  | succ k ih =>
    intro p u
    exact ((west h.B0 (rep (k+2) 1 (rep p 2 [])) u).trans (reduce h ih p 2 u)).trans
      (east h.B2 _ _)

end BB.Cross
