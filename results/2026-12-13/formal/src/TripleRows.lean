import TripleCore
namespace BB.Triple
open Pairs (Run east west forward backward stay)
open TwentyTwo (P Y fall seed)
open TwentyTwo.Third (Z)
def Call (tm : TM) (r k : Nat) (f : Nat → Nat) :=
  ∀ m u, Run tm (X r k m (4::u)) (X r k (f m) u)

def Reset (tm : TM) (r : Nat) := ∀ k u, Run tm (L C (rep r 3 []) (rep (k+1) 2 u)) (X r k (seed r) u)

variable {tm : TM} {r k : Nat} {f : Nat → Nat}

theorem calls (c : Call tm r k f) (m j : Nat) (u : Word) :
    Run tm (X r k m (rep j 4 u)) (X r k (iter f j m) u) := by
  induction j generalizing m with
  | zero => exact stay _
  | succ j ih =>
    rw [iter_add]
    exact (c m (rep j 4 u)).trans (ih _)

theorem after (c : Call tm r k f) (p : Reset tm r) (m e : Nat) (u : Word) :
    Run tm (Ready r (k+1) m e u) (X r k (iter f (m+1) (seed r)) (cons0 e u)) :=
  (p k _).trans (calls c (seed r) (m+1) _)

variable (h : Core tm)
include h
theorem up (c : Call tm r k f) (p : Reset tm r) :
    Call tm r (k+1) (fun m => iter f (m+1) (seed r)) := by
  intro m u
  exact (prep0 h _ _ _ _).trans ((after c p m 2 u).trans (east h.F2 _ _))

theorem row (a : Nat → Nat → Nat) (p : Reset tm r)
    (d : ∀ k m, a (k+1) m=iter (a k) (m+1) (seed r))
    (e : Call tm r 0 (a 0)) (j : Nat) :
    Call tm r j (a j) := by
  induction j with
  | zero => exact e
  | succ j ih =>
    rw [show a (j+1)=(fun m => iter (a j) (m+1) (seed r)) from funext (d j)]
    exact up h ih p

theorem descend (a : Nat → Nat → Nat) (p : Reset tm r)
    (d : ∀ k m, a (k+1) m=iter (a k) (m+1) (seed r))
    (e : Call tm r 0 (a 0)) (j m : Nat) (u : Word) :
    Run tm (X r j m (cons0 0 u)) (X r 0 (fall a j m) (cons0 0 u)) := by
  induction j generalizing m with
  | zero => exact stay _
  | succ j ih =>
    have b := after (row h a p d e j) p m 0 u
    rw [←d] at b
    exact ((prep3 h _ _ _ _).trans b).trans (ih _)

theorem ascend (k m : Nat) (u : Word) :
    Run tm (X 0 k m (cons0 0 u)) (X 1 0 (fall P k m + 2) u) :=
  (descend h P (r:=0) (low h) (fun _ _ => rfl) (seed0 h) k m u).trans (seed3 h _ u)

theorem zeroY : Call tm 1 0 (Y 0) := by
  intro m u
  exact (top0 h m u).trans (ascend h (m+1) 1 u)

theorem yCall (k : Nat) : Call tm 1 k (Y k) :=
  row h Y (r:=1) (high h) (fun _ _ => rfl) (zeroY h) k

theorem yDown (k m : Nat) (u : Word) :
    Run tm (X 1 k m (cons0 0 u)) (X 1 0 (fall Y k m) (cons0 0 u)) :=
  descend h Y (r:=1) (high h) (fun _ _ => rfl) (zeroY h) k m u

theorem finish (k m : Nat) (u : Word) :
    Run tm (X 1 k m (cons0 0 u)) (endD (fall Y k m) u) :=
  (yDown h k m u).trans (top3 h _ u)

def endF (m : Nat) (u : Word) := R F [] (3::rep (m+2) 4 (2::u))

theorem exitD (m : Nat) (u : Word) :
    Run tm (endD m u) (X 2 0 (m+2) u) := by
  have a := (backZero h.D0 (rep (m+2) 1 []) u).trans (backward h.F1 (m+2) [] (2::u))
  have b := (backZero h.F0 [] (rep (m+2) 4 (2::u))).trans (east h.B0 [] (0::rep (m+2) 4 (2::u)))
  have c := (east h.A0 [3] (rep (m+2) 4 (2::u))).trans (forward h.E4 (m+2) [3,3] (2::u))
  exact (a.trans b).trans (c.trans (east h.E2 _ _))

theorem rise (k m : Nat) (u : Word) :
    Run tm (X 1 k m (cons0 0 u)) (X 2 0 (fall Y k m + 2) u) :=
  (finish h k m u).trans (exitD h _ _)

theorem high2 : Reset tm 2 := by
  intro k u
  have a := (east h.C3 [3] (2::rep k 2 u)).trans (west h.D2 [1,3] _)
  have b := (a.trans (west h.C1 [3] _)).trans (high h 0 (cons0 0 (rep k 2 u)))
  have c := columns h 2 0 5 k u
  rw [Nat.zero_add] at c
  exact (b.trans (rise h 0 3 _)).trans c

theorem zeroZ : Call tm 2 0 (Z 0) := by
  intro m u
  have a := (east h.C3 [3] (rep (m+1) 4 (2::u))).trans (forward h.D4 (m+1) [1,3] (2::u))
  rw [rep_snoc_one] at a
  have b := (a.trans (west h.D2 _ u)).trans (backward h.C1 (m+2) [3] (cons0 0 u))
  have c := b.trans (high h (m+1) (cons0 0 u))
  exact (prep0 h 2 0 m u).trans (c.trans (rise h (m+1) 3 _))

theorem finishZ (m : Nat) (u : Word) :
    Run tm (X 2 0 m (cons0 0 u)) (endF m u) := by
  have a := (east h.C3 [3] (rep (m+1) 4 (cons0 0 u))).trans (forward h.D4 (m+1) [1,3] (cons0 0 u))
  rw [rep_snoc_one] at a
  have b := (a.trans (backZero h.D0 _ u)).trans (backward h.F1 (m+2) [3] (2::u))
  exact (prep3 h 2 0 m u).trans b

theorem last (k m : Nat) (u : Word) :
    Run tm (X 2 k m (cons0 0 u)) (endF (fall Z k m) u) :=
  (descend h Z (r:=2) (high2 h) (fun _ _ => rfl) (zeroZ h) k m u).trans (finishZ h _ _)

end BB.Triple
