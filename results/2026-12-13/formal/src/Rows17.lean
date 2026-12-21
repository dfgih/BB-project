import Hot17
namespace BB.Seventeen
open Pairs (Run east west forward backward stay)

def P : Nat → Nat → Nat
  | 0,x => x+1
  | k+1,x => iter (P k) (2*x+2) 0

def fall (f : Nat → Nat → Nat) : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => fall f k (f (k+1) x)

def Y : Nat → Nat → Nat
  | 0,x => fall P (2*x+2) 0 + 1
  | k+1,x => iter (Y k) (2*x+2) 1

def Call (tm : TM) (r k : Nat) (f : Nat → Nat) :=
  ∀ m u, Run tm (X r k m (1::u)) (X r k (f m) u)

def Reset (tm : TM) (r : Nat) := ∀ k u, Run tm (L A (rep r 5 []) (rep (k+1) 3 u)) (X r k r u)

variable {tm : TM} {r k : Nat} {f : Nat → Nat}

theorem calls (c : Call tm r k f) (m j : Nat) (u : Word) :
    Run tm (X r k m (rep j 1 u)) (X r k (iter f j m) u) := by
  induction j generalizing m with
  | zero => exact stay _
  | succ j ih =>
    rw [iter_add]
    exact (c m (rep j 1 u)).trans (ih _)

theorem after (c : Call tm r k f) (p : Reset tm r) (m e : Nat) (u : Word) :
    Run tm (Ready r (k+1) m e u) (X r k (iter f (2*m+2) r) (e::u)) :=
  (p k _).trans (calls c r (2*m+2) _)

variable (h : Core tm)
include h
theorem up (c : Call tm r k f) (p : Reset tm r) :
    Call tm r (k+1) (fun m => iter f (2*m+2) r) := by
  intro m u
  exact (prep1 h _ _ _ _).trans ((after c p m 3 u).trans (east h.C3 _ _))

theorem row (a : Nat → Nat → Nat) (p : Reset tm r)
    (d : ∀ k m, a (k+1) m=iter (a k) (2*m+2) r)
    (e : Call tm r 0 (a 0)) (j : Nat) :
    Call tm r j (a j) := by
  induction j with
  | zero => exact e
  | succ j ih =>
    rw [show a (j+1)=(fun m => iter (a j) (2*m+2) r) from funext (d j)]
    exact up h ih p

theorem descend (a : Nat → Nat → Nat) (p : Reset tm r)
    (d : ∀ k m, a (k+1) m=iter (a k) (2*m+2) r)
    (e : Call tm r 0 (a 0)) (j m : Nat) (u : Word) :
    Run tm (X r j m (4::u)) (X r 0 (fall a j m) (4::u)) := by
  induction j generalizing m with
  | zero => exact stay _
  | succ j ih =>
    have b := after (row h a p d e j) p m 4 u
    rw [←d] at b
    exact ((prep4 h _ _ _ _).trans b).trans (ih _)

theorem ascend (k m : Nat) (u : Word) :
    Run tm (X 0 k m (4::u)) (X 1 0 (fall P k m + 1) u) :=
  (descend h P (r:=0) (low h) (fun _ _ => rfl) (seed1 h) k m u).trans (seed4 h _ u)

theorem zeroY : Call tm 1 0 (Y 0) := by
  intro m u
  exact (top1 h m u).trans (ascend h (2*m+2) 0 u)

theorem yCall (k : Nat) : Call tm 1 k (Y k) :=
  row h Y (r:=1) (high h) (fun _ _ => rfl) (zeroY h) k

theorem yDown (k m : Nat) (u : Word) :
    Run tm (X 1 k m (4::u)) (X 1 0 (fall Y k m) (4::u)) :=
  descend h Y (r:=1) (high h) (fun _ _ => rfl) (zeroY h) k m u

theorem finish (k m : Nat) (u : Word) :
    Run tm (X 1 k m (4::u)) (endD (fall Y k m) u) :=
  (yDown h k m u).trans (top4 h _ u)

theorem swing (m j : Nat) (u : Word) :
    Run tm (L A (rep (j+1) 2 (stack 1 m)) (4::u)) (X 1 (2*m+1+j) 1 (4::u)) := by
  have a := (backward h.A2 (j+1) (stack 1 m) (4::u)).trans (mirror h (2*m+1) (j+1) [5] u)
  rw [show j+1+(2*m+1)=2*m+1+j+1 by omega] at a
  exact a.trans (high h _ _)

end BB.Seventeen
