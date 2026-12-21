import Rows17
namespace BB.Seventeen.Three
open Pairs (Run east west forward backward stay)
structure Rich (tm : TM) extends Core tm : Prop where
  D4 : tm D 4 = some ⟨3,Dir.L,some E⟩
  E2 : tm E 2 = some ⟨5,Dir.L,some E⟩
  B5 : tm B 5 = some ⟨5,Dir.R,some B⟩

def Z : Nat → Nat → Nat
  | 0,m => fall Y (2*m+3) 1
  | k+1,m => iter (Z k) (2*m+3) 1

def stk (m : Nat) := rep (2*m+2) 3 [5,5]
def X2 (k m : Nat) (u : Word) := R C (rep (k+1) 2 (stk m)) u
def phase (k m e : Nat) (u : Word) :=
  L A [5,5] (rep k 3 (rep (2*m+3) 1 (e::u)))
def goal (v : Nat) (u : Word) := L E [5] (5::rep (2*v+3) 1 (3::u))

variable {tm : TM} (h : Rich tm)
include h

theorem leave (m : Nat) (u : Word) :
    Run tm (endD m u) (X2 0 m u) := by
  let a := 2*m+2
  have g := (west h.D4 (rep a 3 [2]) u).trans (backward h.E3 a [2] (3::u))
  have b := ((west h.E2 [] (rep a 1 (3::u))).trans (east h.E0 [] _)).trans (east h.B5 [5] _)
  exact (g.trans b).trans ((forward h.B1 a [5,5] (3::u)).trans (east h.B3 _ u))

theorem stepUp (j m : Nat) (u : Word) :
    Run tm (X 1 j m (4::u)) (X2 0 (fall Y j m) u) :=
  (finish h.toCore j m u).trans (leave h _ u)

theorem start1 (k m : Nat) (u : Word) :
    Run tm (X2 k m (1::u)) (phase k m 3 u) :=
  (west h.C1 _ u).trans (pivot h.toCore (2*m+2) k [5,5] _)
theorem start4 (k m : Nat) (u : Word) :
    Run tm (X2 k m (4::u)) (phase k m 4 u) :=
  (west h.C4 _ u).trans (pivot h.toCore (2*m+2) k [5,5] _)

theorem feed (k : Nat) (u : Word) :
    Run tm (X2 0 1 (rep k 3 u)) (X2 k 1 u) := by
  have g := forward h.C3 k (2::stk 1) u
  rw [rep_snoc_one] at g
  exact g

theorem reset (k : Nat) (u : Word) :
    Run tm (L A [5,5] (rep (k+1) 3 u)) (X2 k 1 u) := by
  have a : Reaches tm (L A [5,5] (rep (k+1) 3 u)) (L A [5] (3::4::rep k 3 u)) 3 := by
    simp [L,Pairs.left,Reaches,steps,step,h.A5,h.A2,h.D3,rep,cons0]
  have b := high h.toCore 0 (4::rep k 3 u)
  exact ((show Run tm _ _ from ⟨_,a⟩).trans b).trans ((stepUp h 0 1 _).trans (feed h k u))

theorem root1 (m : Nat) (u : Word) : Run tm (X2 0 m (1::u)) (X2 0 (Z 0 m) u) := by
  let a := 2*m+3
  have b := (east h.A5 [5] (rep a 1 (3::u))).trans (forward h.D1 a [2,5] (3::u))
  have c := (b.trans (west h.D3 _ u)).trans (mirror h.toCore a 0 [2,5] u)
  rw [Nat.zero_add] at c
  have d := (west h.A2 [5] (rep a 3 (4::u))).trans (high h.toCore a (4::u))
  exact ((start1 h 0 m u).trans c).trans (d.trans (stepUp h a 1 u))

theorem root4 (m : Nat) (u : Word) : Run tm (X2 0 m (4::u)) (goal m u) := by
  let a := 2*m+3
  have b := (east h.A5 [5] (rep a 1 (4::u))).trans (forward h.D1 a [2,5] (4::u))
  have c := (b.trans (west h.D4 _ u)).trans (backward h.E3 a [2,5] (3::u))
  exact ((start4 h 0 m u).trans c).trans (west h.E2 [5] _)

def ZCall (tm : TM) (k : Nat) := ∀ m u, Run tm (X2 k m (1::u)) (X2 k (Z k m) u)

omit h in
theorem zMany {k} (p : ZCall tm k) (j m : Nat) (u : Word) :
    Run tm (X2 k m (rep j 1 u)) (X2 k (iter (Z k) j m) u) := by
  induction j generalizing m with
  | zero => exact stay _
  | succ j ih =>
    rw [iter_add]
    exact (p m (rep j 1 u)).trans (ih _)

theorem iterate {k} (p : ZCall tm k) (m e : Nat) (u : Word) :
    Run tm (phase (k+1) m e u) (X2 k (Z (k+1) m) (e::u)) :=
  (reset h k _).trans (zMany p (2*m+3) 1 _)

theorem zCall (k : Nat) : ZCall tm k := by
  induction k with
  | zero => exact root1 h
  | succ k ih =>
    intro m u
    exact ((start1 h (k+1) m u).trans (iterate h ih m 3 u)).trans (east h.C3 _ _)

theorem complete (k m : Nat) (u : Word) :
    Run tm (X2 k m (4::u)) (goal (fall Z k m) u) := by
  induction k generalizing m with
  | zero => exact root4 h m u
  | succ k ih =>
    exact ((start4 h (k+1) m u).trans (iterate h (zCall h k) m 4 u)).trans (ih _)

end BB.Seventeen.Three
