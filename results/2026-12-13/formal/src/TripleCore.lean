import FiveRow

namespace BB.Triple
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
  A0 : tm A 0 = some ⟨3,Dir.R,some E⟩
  A2 : tm A 2 = some ⟨4,Dir.L,some A⟩
  B0 : tm B 0 = some ⟨3,Dir.R,some A⟩
  B1 : tm B 1 = some ⟨4,Dir.L,some C⟩
  C0 : tm C 0 = some ⟨2,Dir.R,some E⟩
  C1 : tm C 1 = some ⟨2,Dir.L,some C⟩
  C2 : tm C 2 = some ⟨1,Dir.R,some C⟩
  C3 : tm C 3 = some ⟨1,Dir.R,some D⟩
  C4 : tm C 4 = some ⟨4,Dir.L,some B⟩
  D0 : tm D 0 = some ⟨2,Dir.L,some F⟩
  D2 : tm D 2 = some ⟨0,Dir.L,some C⟩
  D4 : tm D 4 = some ⟨1,Dir.R,some D⟩
  E0 : tm E 0 = some ⟨2,Dir.L,some A⟩
  E2 : tm E 2 = some ⟨1,Dir.R,some F⟩
  E4 : tm E 4 = some ⟨2,Dir.R,some E⟩
  F0 : tm F 0 = some ⟨0,Dir.L,some B⟩
  F1 : tm F 1 = some ⟨4,Dir.L,some F⟩
  F2 : tm F 2 = some ⟨1,Dir.R,some F⟩
  F4 : tm F 4 = some ⟨2,Dir.L,some B⟩

def stack (r m : Nat) := rep m 2 (rep r 3 [])
def X (r k m : Nat) (u : Word) := R F (rep (k+1) 1 (stack r m)) u
def Ready (r k m e : Nat) (u : Word) := L C (rep r 3 []) (rep k 2 (rep (m+1) 4 (cons0 e u)))
def endD (v : Nat) (u : Word) := R D (rep (v+2) 1 []) (cons0 0 u)
variable {tm : TM}

theorem backZero {q x p} (a : tm q 0 = some ⟨x,.L,some p⟩) (l u : Word) :
    Run tm (R q l (cons0 0 u)) (L p l (cons0 x u)) := by
  cases u <;> exact west a _ _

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
  (west h.F4 _ u).trans (pivot h m k _ _)
theorem prep3 (r k m : Nat) (u : Word) :
    Run tm (X r k m (cons0 0 u)) (Ready r k m 0 u) :=
  (backZero h.F0 _ u).trans (pivot h m k _ _)

theorem columns (r k m j : Nat) (u : Word) :
    Run tm (X r k m (rep j 2 u)) (X r (k+j) m u) := by
  have g := forward h.F2 j (rep (k+1) 1 (stack r m)) u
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
    Run tm (X 0 0 m (cons0 0 u)) (X 1 0 (m+2) u) := by
  have a := (east h.C0 [] (rep (m+1) 4 (cons0 0 u))).trans (forward h.E4 (m+1) [2] (cons0 0 u))
  rw [rep_snoc_one] at a
  have b := (a.trans (backZero h.E0 _ u)).trans (backward h.A2 (m+2) [] (2::u))
  have c := (east h.A0 [] (rep (m+2) 4 (2::u))).trans (forward h.E4 (m+2) [3] (2::u))
  exact ((prep3 h 0 0 m u).trans b).trans (c.trans (east h.E2 _ _))

theorem high (k : Nat) (u : Word) :
    Run tm (L C [3] (rep (k+1) 2 u)) (X 1 k 3 u) := by
  have a := (east h.C3 [] (2::rep k 2 u)).trans (west h.D2 [1] _)
  have b := (a.trans (west h.C1 [] _)).trans (low h 0 (cons0 0 (rep k 2 u)))
  have c := columns h 1 0 3 k u
  rw [Nat.zero_add] at c
  exact (b.trans (seed3 h 1 _)).trans c

theorem top0 (m : Nat) (u : Word) :
    Run tm (X 1 0 m (4::u)) (X 0 (m+1) 1 (cons0 0 u)) := by
  have a := (east h.C3 [] (rep (m+1) 4 (2::u))).trans (forward h.D4 (m+1) [1] (2::u))
  rw [rep_snoc_one] at a
  have b := (a.trans (west h.D2 _ u)).trans (backward h.C1 (m+2) [] (cons0 0 u))
  exact (prep0 h 1 0 m u).trans (b.trans (low h (m+1) _))

theorem top3 (m : Nat) (u : Word) :
    Run tm (X 1 0 m (cons0 0 u)) (endD m u) := by
  have a := (east h.C3 [] (rep (m+1) 4 (cons0 0 u))).trans (forward h.D4 (m+1) [1] (cons0 0 u))
  rw [rep_snoc_one] at a
  exact (prep3 h 1 0 m u).trans a

end BB.Triple
