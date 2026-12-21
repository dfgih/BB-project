import Instr

namespace BB.TwentyTwo
open Pairs (Run east west forward backward stay)
abbrev A := 0
abbrev B := 1
abbrev C := 2
abbrev D := 3
abbrev E := 4
abbrev R := Pairs.right
abbrev L := Pairs.left
abbrev Word := List Nat
structure Core (tm : TM) : Prop where
  A1 : tm A 1 = some ⟨1,Dir.L,some B⟩
  A2 : tm A 2 = some ⟨1,Dir.R,some A⟩
  A4 : tm A 4 = some ⟨2,Dir.L,some B⟩
  B0 : tm B 0 = some ⟨3,Dir.R,some E⟩
  B1 : tm B 1 = some ⟨4,Dir.L,some C⟩
  B2 : tm B 2 = some ⟨4,Dir.L,some B⟩
  C0 : tm C 0 = some ⟨2,Dir.R,some E⟩
  C1 : tm C 1 = some ⟨2,Dir.L,some C⟩
  C2 : tm C 2 = some ⟨1,Dir.R,some C⟩
  C3 : tm C 3 = some ⟨1,Dir.R,some D⟩
  C4 : tm C 4 = some ⟨4,Dir.L,some B⟩
  D2 : tm D 2 = some ⟨1,Dir.L,some C⟩
  D4 : tm D 4 = some ⟨1,Dir.R,some D⟩
  E1 : tm E 1 = some ⟨2,Dir.L,some B⟩
  E2 : tm E 2 = some ⟨1,Dir.R,some A⟩
  E4 : tm E 4 = some ⟨2,Dir.R,some E⟩

def stack (r m : Nat) := rep m 2 (rep r 3 [])
def X (r k m : Nat) (u : Word) := R A (rep (k+1) 1 (stack r m)) u
def Ready (r k m e : Nat) (u : Word) := L C (rep r 3 []) (rep k 2 (rep (m+1) 4 (e::u)))
def endD (v : Nat) (u : Word) := R D (rep (v+2) 1 []) (1::u)
variable {tm : TM}

variable (h : Core tm)
include h
theorem pivot (a k : Nat) (l u : Word) :
    Run tm (L B (rep (k+1) 1 (rep a 2 l)) u)
      (L C l (rep k 2 (rep (a+1) 4 u))) := by
  induction a generalizing u with
  | zero =>
    exact (west h.B1 (rep k 1 l) u).trans (backward h.C1 k l (4::u))
  | succ a ih =>
    let x := rep a 2 l
    have p := (west h.B1 (rep k 1 (2::x)) u).trans (backward h.C1 k (2::x) (4::u))
    have q := (forward h.C2 (k+1) x (4::u)).trans (west h.C4 _ u)
    have g := ih (4::u)
    rw [rep_snoc_one] at g
    exact p.trans (q.trans g)

theorem prep0 (r k m : Nat) (u : Word) :
    Run tm (X r k m (4::u)) (Ready r k m 2 u) :=
  (west h.A4 _ u).trans (pivot h m k _ _)
theorem prep3 (r k m : Nat) (u : Word) :
    Run tm (X r k m (1::u)) (Ready r k m 1 u) :=
  (west h.A1 _ u).trans (pivot h m k _ _)

theorem columns (r k m j : Nat) (u : Word) :
    Run tm (X r k m (rep j 2 u)) (X r (k+j) m u) := by
  have g := forward h.A2 j (rep (k+1) 1 (stack r m)) u
  rw [←rep_add,show j+(k+1)=k+j+1 by omega] at g
  exact g

theorem low (k : Nat) (u : Word) :
    Run tm (L C [] (rep (k+1) 2 u)) (X 0 k 1 u) := by
  have a := (east h.C0 [] (2::rep k 2 u)).trans (east h.E2 [2] _)
  have b := columns h 0 0 1 k u
  rw [Nat.zero_add] at b
  exact a.trans b

theorem seed0 (m : Nat) (u : Word) :
    Run tm (X 0 0 m (4::u)) (X 0 0 (m+2) u) := by
  have a := (east h.C0 [] (rep (m+1) 4 (2::u))).trans (forward h.E4 (m+1) [2] (2::u))
  rw [rep_snoc_one] at a
  exact ((prep0 h 0 0 m u).trans a).trans (east h.E2 _ _)

theorem seed3 (m : Nat) (u : Word) :
    Run tm (X 0 0 m (1::u)) (X 1 0 (m+2) u) := by
  have a := (east h.C0 [] (rep (m+1) 4 (1::u))).trans (forward h.E4 (m+1) [2] (1::u))
  rw [rep_snoc_one] at a
  have b := (a.trans (west h.E1 _ u)).trans (backward h.B2 (m+2) [] (2::u))
  have c := (east h.B0 [] (rep (m+2) 4 (2::u))).trans (forward h.E4 (m+2) [3] (2::u))
  exact ((prep3 h 0 0 m u).trans b).trans (c.trans (east h.E2 _ _))

theorem high (k : Nat) (u : Word) :
    Run tm (L C [3] (rep (k+1) 2 u)) (X 1 k 3 u) := by
  have a := (east h.C3 [] (2::rep k 2 u)).trans (west h.D2 [1] _)
  have b := (a.trans (west h.C1 [] _)).trans (low h 0 (1::rep k 2 u))
  have c := columns h 1 0 3 k u
  rw [Nat.zero_add] at c
  exact (b.trans (seed3 h 1 _)).trans c

theorem top0 (m : Nat) (u : Word) :
    Run tm (X 1 0 m (4::u)) (X 0 (m+1) 1 (1::u)) := by
  have a := (east h.C3 [] (rep (m+1) 4 (2::u))).trans (forward h.D4 (m+1) [1] (2::u))
  rw [rep_snoc_one] at a
  have b := (a.trans (west h.D2 _ u)).trans (backward h.C1 (m+2) [] (1::u))
  exact (prep0 h 1 0 m u).trans (b.trans (low h (m+1) _))

theorem top3 (m : Nat) (u : Word) :
    Run tm (X 1 0 m (1::u)) (endD m u) := by
  have a := (east h.C3 [] (rep (m+1) 4 (1::u))).trans (forward h.D4 (m+1) [1] (1::u))
  rw [rep_snoc_one] at a
  exact (prep3 h 1 0 m u).trans a

end BB.TwentyTwo
