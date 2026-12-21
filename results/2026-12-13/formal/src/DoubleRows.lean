import DoubleCore
namespace BB.Double
open Pairs (Run east west forward backward stay)
open TwentyTwo (P Y fall seed)
open TwentyTwo.Third (Z)
def Call (tm : TM) (r k : Nat) (f : Nat → Nat) :=
  ∀ m u, Run tm (X r k m (3::u)) (X r k (f m) u)

def Reset (tm : TM) (r : Nat) := ∀ k u, Run tm (L C (rep r 3 []) (rep (k+1) 5 u)) (X r k (seed r) u)

variable {tm : TM} {r k : Nat} {f : Nat → Nat}

theorem calls (c : Call tm r k f) (m j : Nat) (u : Word) :
    Run tm (X r k m (rep j 3 u)) (X r k (iter f j m) u) := by
  induction j generalizing m with
  | zero => exact stay _
  | succ j ih =>
    rw [iter_add]
    exact (c m (rep j 3 u)).trans (ih _)

theorem after (c : Call tm r k f) (p : Reset tm r) (m e : Nat) (u : Word) :
    Run tm (Ready r (k+1) m e u) (X r k (iter f (m+1) (seed r)) (e::u)) :=
  (p k _).trans (calls c (seed r) (m+1) _)

variable (h : Core tm)
include h
theorem up (c : Call tm r k f) (p : Reset tm r) :
    Call tm r (k+1) (fun m => iter f (m+1) (seed r)) := by
  intro m u
  exact (prep0 h _ _ _ _).trans ((after c p m 5 u).trans (east h.A5 _ _))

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
    Run tm (X r j m (4::u)) (X r 0 (fall a j m) (4::u)) := by
  induction j generalizing m with
  | zero => exact stay _
  | succ j ih =>
    have b := after (row h a p d e j) p m 4 u
    rw [←d] at b
    exact ((prep3 h _ _ _ _).trans b).trans (ih _)

theorem ascend (k m : Nat) (u : Word) :
    Run tm (X 0 k m (4::u)) (X 1 0 (fall P k m + 2) u) :=
  (descend h P (r:=0) (low h) (fun _ _ => rfl) (seed0 h) k m u).trans (seed3 h _ u)

theorem zeroY : Call tm 1 0 (Y 0) := by
  intro m u
  exact (top0 h m u).trans (ascend h (m+1) 1 u)

theorem yCall (k : Nat) : Call tm 1 k (Y k) :=
  row h Y (r:=1) (high h) (fun _ _ => rfl) (zeroY h) k

theorem yDown (k m : Nat) (u : Word) :
    Run tm (X 1 k m (4::u)) (X 1 0 (fall Y k m) (4::u)) :=
  descend h Y (r:=1) (high h) (fun _ _ => rfl) (zeroY h) k m u

theorem finish (k m : Nat) (u : Word) :
    Run tm (X 1 k m (4::u)) (endD (fall Y k m) u) :=
  (yDown h k m u).trans (top3 h _ u)

def endF (m : Nat) (u : Word) := R F [] (3::rep (m+2) 3 (5::u))

theorem exitD (m : Nat) (u : Word) :
    Run tm (endD m u) (X 2 0 (m+2) u) := by
  have a := (west h.C4 (rep (m+2) 1 []) u).trans (backward h.F1 (m+2) [] (5::u))
  have b := (west h.F0 [] (rep (m+2) 3 (5::u))).trans (east h.E0 [] (0::rep (m+2) 3 (5::u)))
  have c := (east h.E0 [3] (rep (m+2) 3 (5::u))).trans (forward h.E3 (m+2) [3,3] (5::u))
  exact (a.trans b).trans (c.trans (east h.E5 _ _))

theorem rise (k m : Nat) (u : Word) :
    Run tm (X 1 k m (4::u)) (X 2 0 (fall Y k m + 2) u) :=
  (finish h k m u).trans (exitD h _ _)

theorem high2 : Reset tm 2 := by
  intro k u
  have a := (east h.C3 [3] (5::rep k 5 u)).trans (west h.C5 [1,3] _)
  have b := (a.trans (west h.C1 [3] _)).trans (high h 0 (4::rep k 5 u))
  have c := columns h 2 0 5 k u
  rw [Nat.zero_add] at c
  exact (b.trans (rise h 0 3 _)).trans c

theorem zeroZ : Call tm 2 0 (Z 0) := by
  intro m u
  have a := (east h.C3 [3] (rep (m+1) 3 (5::u))).trans (forward h.C3 (m+1) [1,3] (5::u))
  rw [rep_snoc_one] at a
  have b := (a.trans (west h.C5 _ u)).trans (backward h.C1 (m+2) [3] (4::u))
  have c := b.trans (high h (m+1) (4::u))
  exact (prep0 h 2 0 m u).trans (c.trans (rise h (m+1) 3 _))

theorem finishZ (m : Nat) (u : Word) :
    Run tm (X 2 0 m (4::u)) (endF m u) := by
  have a := (east h.C3 [3] (rep (m+1) 3 (4::u))).trans (forward h.C3 (m+1) [1,3] (4::u))
  rw [rep_snoc_one] at a
  have b := (a.trans (west h.C4 _ u)).trans (backward h.F1 (m+2) [3] (5::u))
  exact (prep3 h 2 0 m u).trans b

theorem last (k m : Nat) (u : Word) :
    Run tm (X 2 k m (4::u)) (endF (fall Z k m) u) :=
  (descend h Z (r:=2) (high2 h) (fun _ _ => rfl) (zeroZ h) k m u).trans (finishZ h _ _)

end BB.Double
