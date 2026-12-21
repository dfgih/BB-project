import Instr
namespace BB.Seventeen
open Pairs (Run east west forward backward stay)
abbrev A := 2
abbrev B := 1
abbrev C := 0
abbrev D := 3
abbrev E := 4
abbrev R := Pairs.right
abbrev L := Pairs.left
abbrev Word := List Nat
/- logical AC swapped: 3RB1LB3LA2RA4LA2RD_---3RB1LA2RC3LE---_---3LB---2RC4LB---_---3RD---4LA------_5RB------1LE------ -/
structure Core (tm : TM) : Prop where
  A0 : tm A 0 = some ⟨3,Dir.R,some B⟩
  A1 : tm A 1 = some ⟨1,Dir.L,some B⟩
  A2 : tm A 2 = some ⟨3,Dir.L,some A⟩
  A3 : tm A 3 = some ⟨2,Dir.R,some A⟩
  A4 : tm A 4 = some ⟨4,Dir.L,some A⟩
  A5 : tm A 5 = some ⟨2,Dir.R,some D⟩
  B1 : tm B 1 = some ⟨3,Dir.R,some B⟩
  B2 : tm B 2 = some ⟨1,Dir.L,some A⟩
  B3 : tm B 3 = some ⟨2,Dir.R,some C⟩
  B4 : tm B 4 = some ⟨3,Dir.L,some E⟩
  C1 : tm C 1 = some ⟨3,Dir.L,some B⟩
  C3 : tm C 3 = some ⟨2,Dir.R,some C⟩
  C4 : tm C 4 = some ⟨4,Dir.L,some B⟩
  D1 : tm D 1 = some ⟨3,Dir.R,some D⟩
  D3 : tm D 3 = some ⟨4,Dir.L,some A⟩
  E0 : tm E 0 = some ⟨5,Dir.R,some B⟩
  E3 : tm E 3 = some ⟨1,Dir.L,some E⟩

def stack (r m : Nat) := rep (2*m+1) 3 (rep r 5 [])
def X (r k m : Nat) (u : Word) := R C (rep (k+1) 2 (stack r m)) u
def endD (v : Nat) (u : Word) := R D (rep (2*v+2) 3 [2]) (4::u)

variable {tm : TM} (h : Core tm)
include h
theorem pivot (a k : Nat) (l u : Word) :
    Run tm (L B (rep (k+1) 2 (rep a 3 l)) u)
      (L A l (rep k 3 (rep (a+1) 1 u))) := by
  induction a generalizing u with
  | zero =>
    exact (west h.B2 (rep k 2 l) u).trans (backward h.A2 k l (1::u))
  | succ a ih =>
    let x := rep a 3 l
    have p := (west h.B2 (rep k 2 (3::x)) u).trans (backward h.A2 k (3::x) (1::u))
    have q := (forward h.A3 (k+1) x (1::u)).trans (west h.A1 _ u)
    have g := ih (1::u)
    rw [rep_snoc_one] at g
    exact p.trans (q.trans g)

def Ready (r k m e : Nat) (u : Word) := L A (rep r 5 []) (rep k 3 (rep (2*m+2) 1 (e::u)))

theorem prep1 (r k m : Nat) (u : Word) :
    Run tm (X r k m (1::u)) (Ready r k m 3 u) :=
  (west h.C1 _ u).trans (pivot h (2*m+1) k _ _)
theorem prep4 (r k m : Nat) (u : Word) :
    Run tm (X r k m (4::u)) (Ready r k m 4 u) :=
  (west h.C4 _ u).trans (pivot h (2*m+1) k _ _)

theorem mirror (a k : Nat) (l u : Word) :
    Run tm (L A (rep a 3 l) (rep k 3 (4::u))) (L A l (rep (k+a) 3 (4::u))) := by
  induction a generalizing k with
  | zero => exact stay _
  | succ a ih =>
    let x := rep a 3 l
    have g := (forward h.A3 (k+1) x (4::u)).trans (west h.A4 _ u)
    have b := ih (k+1)
    rw [show k+1+a=k+(a+1) by omega] at b
    exact g.trans ((backward h.A2 (k+1) x (4::u)).trans b)

theorem columns (r k m j : Nat) (u : Word) :
    Run tm (X r k m (rep j 3 u)) (X r (k+j) m u) := by
  have g := forward h.C3 j (rep (k+1) 2 (stack r m)) u
  rw [←rep_add,show j+(k+1)=k+j+1 by omega] at g
  exact g

theorem low (k : Nat) (u : Word) :
    Run tm (L A [] (rep (k+1) 3 u)) (X 0 k 0 u) := by
  have g : Reaches tm (L A [] (rep (k+1) 3 u)) (X 0 0 0 (rep k 3 u)) 2 := by
    cases k <;> cases u <;> simp [L,R,Pairs.left,Pairs.right,mkCfgR,Reaches,steps,step,X,stack,h.A0,h.B3,cons0,rep]
  have b := columns h 0 0 0 k u
  rw [Nat.zero_add] at b
  exact (show Run tm _ _ from ⟨_,g⟩).trans b

theorem seed1 (m : Nat) (u : Word) :
    Run tm (X 0 0 m (1::u)) (X 0 0 (m+1) u) := by
  have a := (east h.A0 [] (rep (2*m+2) 1 (3::u))).trans (forward h.B1 (2*m+2) [3] (3::u))
  rw [rep_snoc_one] at a
  have b := a.trans (east h.B3 _ u)
  unfold X stack
  rw [show 2*(m+1)+1=2*m+3 by omega]
  exact (prep1 h 0 0 m u).trans b

theorem seed4 (m : Nat) (u : Word) :
    Run tm (X 0 0 m (4::u)) (X 1 0 (m+1) u) := by
  have a := (east h.A0 [] (rep (2*m+2) 1 (4::u))).trans (forward h.B1 (2*m+2) [3] (4::u))
  rw [rep_snoc_one] at a
  have b := (a.trans (west h.B4 _ u)).trans (backward h.E3 (2*m+3) [] (3::u))
  have c := (east h.E0 [] (rep (2*m+3) 1 (3::u))).trans (forward h.B1 (2*m+3) [5] (3::u))
  unfold X stack
  rw [show 2*(m+1)+1=2*m+3 by omega]
  exact (prep4 h 0 0 m u).trans (b.trans (c.trans (east h.B3 _ u)))

theorem high (k : Nat) (u : Word) :
    Run tm (L A [5] (rep (k+1) 3 u)) (X 1 k 1 u) := by
  have a : Reaches tm (L A [5] (rep (k+1) 3 u)) (X 0 0 0 (4::rep k 3 u)) 5 := by
    simp [L,R,Pairs.left,Pairs.right,mkCfgR,Reaches,steps,step,X,stack,h.A5,h.D3,h.A2,h.A0,h.B3,cons0,rep]
  have b := columns h 1 0 1 k u
  rw [Nat.zero_add] at b
  exact (show Run tm _ _ from ⟨_,a⟩).trans ((seed4 h 0 _).trans b)

theorem top1 (m : Nat) (u : Word) :
    Run tm (X 1 0 m (1::u)) (X 0 (2*m+2) 0 (4::u)) := by
  have a := (east h.A5 [] (rep (2*m+2) 1 (3::u))).trans (forward h.D1 (2*m+2) [2] (3::u))
  have b := (a.trans (west h.D3 _ u)).trans (mirror h (2*m+2) 0 [2] u)
  rw [Nat.zero_add] at b
  exact (prep1 h 1 0 m u).trans (b.trans ((west h.A2 [] _).trans (low h (2*m+2) _)))

theorem top4 (m : Nat) (u : Word) :
    Run tm (X 1 0 m (4::u)) (endD m u) :=
  (prep4 h 1 0 m u).trans ((east h.A5 [] (rep (2*m+2) 1 (4::u))).trans
    (forward h.D1 (2*m+2) [2] (4::u)))

end BB.Seventeen
