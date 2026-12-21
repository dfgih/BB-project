import FiveRow

namespace BB.Double
open Pairs (Run east west forward backward stay)
open TwentyTwo (P Y fall seed)
open TwentyTwo.Third (Z)
abbrev F := 5
abbrev A := 0
abbrev B := 1
abbrev C := 2
abbrev D := 3
abbrev E := 4
abbrev R := Pairs.right
abbrev L := Pairs.left
abbrev Word := List Nat
structure Core (tm : TM) : Prop where
  A0 : tm A 0 = some ⟨4,Dir.L,some C⟩
  A3 : tm A 3 = some ⟨5,Dir.L,some B⟩
  A4 : tm A 4 = some ⟨4,Dir.L,some B⟩
  A5 : tm A 5 = some ⟨1,Dir.R,some A⟩
  B1 : tm B 1 = some ⟨3,Dir.L,some C⟩
  C0 : tm C 0 = some ⟨2,Dir.R,some E⟩
  C1 : tm C 1 = some ⟨5,Dir.L,some C⟩
  C2 : tm C 2 = some ⟨1,Dir.R,some D⟩
  C3 : tm C 3 = some ⟨1,Dir.R,some C⟩
  C4 : tm C 4 = some ⟨5,Dir.L,some F⟩
  C5 : tm C 5 = some ⟨4,Dir.L,some C⟩
  D3 : tm D 3 = some ⟨3,Dir.L,some B⟩
  D4 : tm D 4 = some ⟨1,Dir.R,some A⟩
  D5 : tm D 5 = some ⟨1,Dir.R,some D⟩
  E0 : tm E 0 = some ⟨3,Dir.R,some E⟩
  E2 : tm E 2 = some ⟨3,Dir.L,some E⟩
  E3 : tm E 3 = some ⟨2,Dir.R,some E⟩
  E4 : tm E 4 = some ⟨5,Dir.L,some E⟩
  E5 : tm E 5 = some ⟨1,Dir.R,some A⟩
  F0 : tm F 0 = some ⟨0,Dir.L,some E⟩
  F1 : tm F 1 = some ⟨3,Dir.L,some F⟩

def stack (r m : Nat) := rep m 2 (rep r 3 [])
def X (r k m : Nat) (u : Word) := R A (rep (k+1) 1 (stack r m)) u
def Ready (r k m e : Nat) (u : Word) := L C (rep r 3 []) (rep k 5 (rep (m+1) 3 (e::u)))
def endD (v : Nat) (u : Word) := R C (rep (v+2) 1 []) (4::u)
variable {tm : TM}

variable (h : Core tm)
include h
theorem pivot (a k : Nat) (l u : Word) :
    Run tm (L B (rep (k+1) 1 (rep a 2 l)) u)
      (L C l (rep k 5 (rep (a+1) 3 u))) := by
  induction a generalizing u with
  | zero =>
    exact (west h.B1 (rep k 1 l) u).trans (backward h.C1 k l (3::u))
  | succ a ih =>
    let x := rep a 2 l
    have p := (west h.B1 (rep k 1 (2::x)) u).trans (backward h.C1 k (2::x) (3::u))
    have q := ((east h.C2 x (rep k 5 (3::u))).trans (forward h.D5 k (1::x) (3::u))).trans (west h.D3 _ u)
    rw [rep_snoc_one] at q
    have g := ih (3::u)
    rw [rep_snoc_one] at g
    exact p.trans (q.trans g)

theorem prep0 (r k m : Nat) (u : Word) :
    Run tm (X r k m (3::u)) (Ready r k m 5 u) :=
  (west h.A3 _ u).trans (pivot h m k _ _)
theorem prep3 (r k m : Nat) (u : Word) :
    Run tm (X r k m (4::u)) (Ready r k m 4 u) :=
  (west h.A4 _ u).trans (pivot h m k _ _)

theorem columns (r k m j : Nat) (u : Word) :
    Run tm (X r k m (rep j 5 u)) (X r (k+j) m u) := by
  have g := forward h.A5 j (rep (k+1) 1 (stack r m)) u
  rw [←rep_add,show j+(k+1)=k+j+1 by omega] at g
  exact g

theorem low (k : Nat) (u : Word) :
    Run tm (L C [] (rep (k+1) 5 u)) (X 0 k 1 u) := by
  have a := (east h.C0 [] (5::rep k 5 u)).trans (east h.E5 [2] _)
  have b := columns h 0 0 1 k u
  rw [Nat.zero_add] at b
  exact a.trans b

theorem seed0 (m : Nat) (u : Word) :
    Run tm (X 0 0 m (3::u)) (X 0 0 (m+2) u) := by
  have a := (east h.C0 [] (rep (m+1) 3 (5::u))).trans (forward h.E3 (m+1) [2] (5::u))
  rw [rep_snoc_one] at a
  exact ((prep0 h 0 0 m u).trans a).trans (east h.E5 _ _)

theorem seed3 (m : Nat) (u : Word) :
    Run tm (X 0 0 m (4::u)) (X 1 0 (m+2) u) := by
  have a := (east h.C0 [] (rep (m+1) 3 (4::u))).trans (forward h.E3 (m+1) [2] (4::u))
  rw [rep_snoc_one] at a
  have b := (a.trans (west h.E4 _ u)).trans (backward h.E2 (m+2) [] (5::u))
  have c := (east h.E0 [] (rep (m+2) 3 (5::u))).trans (forward h.E3 (m+2) [3] (5::u))
  exact ((prep3 h 0 0 m u).trans b).trans (c.trans (east h.E5 _ _))

theorem high (k : Nat) (u : Word) :
    Run tm (L C [3] (rep (k+1) 5 u)) (X 1 k 3 u) := by
  have a := (east h.C3 [] (5::rep k 5 u)).trans (west h.C5 [1] _)
  have b := (a.trans (west h.C1 [] _)).trans (low h 0 (4::rep k 5 u))
  have c := columns h 1 0 3 k u
  rw [Nat.zero_add] at c
  exact (b.trans (seed3 h 1 _)).trans c

theorem top0 (m : Nat) (u : Word) :
    Run tm (X 1 0 m (3::u)) (X 0 (m+1) 1 (4::u)) := by
  have a := (east h.C3 [] (rep (m+1) 3 (5::u))).trans (forward h.C3 (m+1) [1] (5::u))
  rw [rep_snoc_one] at a
  have b := (a.trans (west h.C5 _ u)).trans (backward h.C1 (m+2) [] (4::u))
  exact (prep0 h 1 0 m u).trans (b.trans (low h (m+1) _))

theorem top3 (m : Nat) (u : Word) :
    Run tm (X 1 0 m (4::u)) (endD m u) := by
  have a := (east h.C3 [] (rep (m+1) 3 (4::u))).trans (forward h.C3 (m+1) [1] (4::u))
  rw [rep_snoc_one] at a
  exact (prep3 h 1 0 m u).trans a

end BB.Double
