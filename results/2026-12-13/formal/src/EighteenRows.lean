import EighteenCore
namespace BB.Eighteen
open Pairs (Run east west forward backward stay)

def P : Nat → Nat → Nat
  | 0,x => x+3
  | k+1,x => iter (P k) (x+1) 2

def fall (f : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => fall f k (f (k+1) x)

def Y : Nat → Nat → Nat
  | 0,x => fall P (x+1) 2 + 3
  | k+1,x => iter (Y k) (x+1) 5

def Call (tm : TM) (r k : Nat) (f : Nat → Nat) :=
  ∀ m u, Run tm (X r k m (0::u)) (X r k (f m) u)

def seed (r : Nat) := 2+3*r
def Reset (tm : TM) (r : Nat) := ∀ k u, Run tm (L C (rep r 3 []) (rep (k+1) 2 u)) (X r k (seed r) u)

variable {tm : TM} {r k : Nat} {f : Nat → Nat}

theorem calls (c : Call tm r k f) (m j : Nat) (u : Word) :
    Run tm (X r k m (rep j 0 u)) (X r k (iter f j m) u) := by
  induction j generalizing m with
  | zero => exact stay _
  | succ j ih =>
    rw [iter_add]
    exact (c m (rep j 0 u)).trans (ih _)

theorem after (c : Call tm r k f) (p : Reset tm r) (m e : Nat) (u : Word) :
    Run tm (Ready r (k+1) m e u) (X r k (iter f (m+1) (seed r)) (e::u)) :=
  (p k _).trans (calls c (seed r) (m+1) _)

variable (h : Core tm)
include h
theorem up (c : Call tm r k f) (p : Reset tm r) :
    Call tm r (k+1) (fun m => iter f (m+1) (seed r)) := by
  intro m u
  exact (prep0 h _ _ _ _).trans ((after c p m 2 u).trans (east h.B2 _ _))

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
    Run tm (X r j m (3::u)) (X r 0 (fall a j m) (3::u)) := by
  induction j generalizing m with
  | zero => exact stay _
  | succ j ih =>
    have b := after (row h a p d e j) p m 3 u
    rw [←d] at b
    exact ((prep3 h _ _ _ _).trans b).trans (ih _)

theorem ascend (k m : Nat) (u : Word) :
    Run tm (X 0 k m (3::u)) (X 1 0 (fall P k m + 3) u) :=
  (descend h P (r:=0) (low h) (fun _ _ => rfl) (seed0 h) k m u).trans (seed3 h _ u)

theorem zeroY : Call tm 1 0 (Y 0) := by
  intro m u
  exact (top0 h m u).trans (ascend h (m+1) 2 u)

theorem yCall (k : Nat) : Call tm 1 k (Y k) :=
  row h Y (r:=1) (high h) (fun _ _ => rfl) (zeroY h) k

theorem yDown (k m : Nat) (u : Word) :
    Run tm (X 1 k m (3::u)) (X 1 0 (fall Y k m) (3::u)) :=
  descend h Y (r:=1) (high h) (fun _ _ => rfl) (zeroY h) k m u

theorem finish (k m : Nat) (u : Word) :
    Run tm (X 1 k m (3::u)) (endD (fall Y k m) u) :=
  (yDown h k m u).trans (top3 h _ u)

end BB.Eighteen
