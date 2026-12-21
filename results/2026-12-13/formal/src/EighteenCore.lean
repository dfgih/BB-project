import Instr

namespace BB.Eighteen
open Pairs (Run east west forward backward stay)
abbrev A := 5
abbrev B := 1
abbrev C := 2
abbrev D := 3
abbrev E := 4
abbrev R := Pairs.right
abbrev L := Pairs.left
abbrev Word := List Nat
structure Core (tm : TM) : Prop where
  A0 : tm A 0 = some ⟨2,Dir.R,some A⟩
  A1 : tm A 1 = some ⟨0,Dir.L,some C⟩
  A2 : tm A 2 = some ⟨1,Dir.R,some B⟩
  A3 : tm A 3 = some ⟨2,Dir.L,some E⟩
  B0 : tm B 0 = some ⟨2,Dir.L,some A⟩
  B2 : tm B 2 = some ⟨1,Dir.R,some B⟩
  B3 : tm B 3 = some ⟨3,Dir.L,some A⟩
  C0 : tm C 0 = some ⟨0,Dir.L,some A⟩
  C1 : tm C 1 = some ⟨2,Dir.L,some C⟩
  C2 : tm C 2 = some ⟨1,Dir.R,some C⟩
  C3 : tm C 3 = some ⟨1,Dir.R,some D⟩
  D0 : tm D 0 = some ⟨1,Dir.R,some D⟩
  D2 : tm D 2 = some ⟨3,Dir.L,some C⟩
  E0 : tm E 0 = some ⟨3,Dir.R,some A⟩
  E2 : tm E 2 = some ⟨0,Dir.L,some E⟩

def stack (r m : Nat) := rep m 2 (rep r 3 [])
def X (r k m : Nat) (u : Word) := R B (rep (k+1) 1 (stack r m)) u
def Ready (r k m e : Nat) (u : Word) := L C (rep r 3 []) (rep k 2 (rep (m+1) 0 (e::u)))
def endD (v : Nat) (u : Word) := R D (rep (v+2) 1 []) (3::u)
variable {tm : TM}

theorem west0 {q x p} (a : tm q x = some ⟨0,.L,some p⟩) (l r : Word) (ne : r ≠ []) :
    Run tm (R q l (x::r)) (L p l (0::r)) := by
  have g := west a l r
  cases r <;> first | contradiction | exact g

theorem back0 {q x} (a : tm q x = some ⟨0,.L,some q⟩) (k : Nat) (l r : Word) (ne : r ≠ []) :
    Run tm (L q (rep k x l) r) (L q l (rep k 0 r)) := by
  induction k generalizing r with
  | zero => exact stay _
  | succ k ih =>
    rw [rep_succ k 0,←rep_snoc_one]
    exact (west0 a _ _ ne).trans (ih _ (by simp))

variable (h : Core tm)
include h
theorem pivot (a k : Nat) (l u : Word) (ne : u≠[]) :
    Run tm (L A (rep (k+1) 1 (rep a 2 l)) u)
      (L C l (rep k 2 (rep (a+1) 0 u))) := by
  induction a generalizing u with
  | zero =>
    exact (west0 h.A1 (rep k 1 l) u ne).trans (backward h.C1 k l (0::u))
  | succ a ih =>
    let x := rep a 2 l
    have p := (west0 h.A1 (rep k 1 (2::x)) u ne).trans (backward h.C1 k (2::x) (0::u))
    have q := (forward h.C2 (k+1) x (0::u)).trans (west0 h.C0 _ u ne)
    have g := ih (0::u) (by simp)
    rw [rep_snoc_one] at g
    exact p.trans (q.trans g)

theorem prep0 (r k m : Nat) (u : Word) :
    Run tm (X r k m (0::u)) (Ready r k m 2 u) :=
  (west h.B0 _ u).trans (pivot h m k _ _ (by simp [cons0]))
theorem prep3 (r k m : Nat) (u : Word) :
    Run tm (X r k m (3::u)) (Ready r k m 3 u) :=
  (west h.B3 _ u).trans (pivot h m k _ _ (by simp [cons0]))

theorem columns (r k m j : Nat) (u : Word) :
    Run tm (X r k m (rep j 2 u)) (X r (k+j) m u) := by
  have g := forward h.B2 j (rep (k+1) 1 (stack r m)) u
  rw [←rep_add,show j+(k+1)=k+j+1 by omega] at g
  exact g

theorem leftEnd (u : Word) (ne : u ≠ []) :
    Run tm (L C [] u) (R A [2,2] u) := by
  cases u with
  | nil => contradiction
  | cons x v =>
    have a := west0 h.C0 [] (x::v) (by simp)
    exact (a.trans (east h.A0 [] (0::x::v))).trans (east h.A0 [2] _)

theorem low (k : Nat) (u : Word) :
    Run tm (L C [] (rep (k+1) 2 u)) (X 0 k 2 u) := by
  have a := (leftEnd h (2::rep k 2 u) (by simp)).trans (east h.A2 [2,2] _)
  have b := columns h 0 0 2 k u
  rw [Nat.zero_add] at b
  exact a.trans b

theorem seed0 (m : Nat) (u : Word) :
    Run tm (X 0 0 m (0::u)) (X 0 0 (m+3) u) := by
  have a := (leftEnd h (rep (m+1) 0 (2::u)) (by simp [rep])).trans (forward h.A0 (m+1) [2,2] (2::u))
  rw [rep_snoc_one,rep_snoc_one] at a
  exact ((prep0 h 0 0 m u).trans a).trans (east h.A2 _ _)

theorem seed3 (m : Nat) (u : Word) :
    Run tm (X 0 0 m (3::u)) (X 1 0 (m+3) u) := by
  have a := (leftEnd h (rep (m+1) 0 (3::u)) (by simp [rep])).trans (forward h.A0 (m+1) [2,2] (3::u))
  rw [rep_snoc_one,rep_snoc_one] at a
  have b := (a.trans (west h.A3 _ u)).trans (back0 h.E2 (m+3) [] (2::u) (by simp))
  have c := (east h.E0 [] (rep (m+3) 0 (2::u))).trans (forward h.A0 (m+3) [3] (2::u))
  exact ((prep3 h 0 0 m u).trans b).trans (c.trans (east h.A2 _ _))

theorem high (k : Nat) (u : Word) :
    Run tm (L C [3] (rep (k+1) 2 u)) (X 1 k 5 u) := by
  have a := (east h.C3 [] (2::rep k 2 u)).trans (west h.D2 [1] _)
  have b := (a.trans (west h.C1 [] _)).trans (low h 0 (3::rep k 2 u))
  have c := columns h 1 0 5 k u
  rw [Nat.zero_add] at c
  exact (b.trans (seed3 h 2 _)).trans c

theorem top0 (m : Nat) (u : Word) :
    Run tm (X 1 0 m (0::u)) (X 0 (m+1) 2 (3::u)) := by
  have a := (east h.C3 [] (rep (m+1) 0 (2::u))).trans (forward h.D0 (m+1) [1] (2::u))
  rw [rep_snoc_one] at a
  have b := (a.trans (west h.D2 _ u)).trans (backward h.C1 (m+2) [] (3::u))
  exact (prep0 h 1 0 m u).trans (b.trans (low h (m+1) _))

theorem top3 (m : Nat) (u : Word) :
    Run tm (X 1 0 m (3::u)) (endD m u) := by
  have a := (east h.C3 [] (rep (m+1) 0 (3::u))).trans (forward h.D0 (m+1) [1] (3::u))
  rw [rep_snoc_one] at a
  exact (prep3 h 1 0 m u).trans a

end BB.Eighteen
