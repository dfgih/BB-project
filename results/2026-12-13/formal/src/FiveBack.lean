import FiveRow
namespace BB.TwentyTwo.Third
open Pairs (Run east west forward backward stay)
def W (m k : Nat) (u : Word) := R C (rep k 1 (stack 2 m)) u
def V (m k : Nat) (u : Word) := L C (rep k 1 (stack 2 m)) u
variable {tm : TM} (h : More tm)
include h

theorem reflect (m k : Nat) : Run tm (W m k []) (V m k [1,1]) := by
  let l := rep k 1 (stack 2 m)
  have a := (east h.toCore.C0 l []).trans (west h.E0 (2::l) [])
  exact a.trans (west h.toCore.D2 l [1])

theorem flip (m k : Nat) (u : Word) :
    Run tm (V (m+1) k u) (W m (k+1) u) :=
  (backward h.toCore.C1 k (2::stack 2 m) u).trans (forward h.toCore.C2 (k+1) (stack 2 m) u)

theorem left (m k : Nat) (u : Word) :
    Run tm (W m k (1::u)) (L C (stack 2 m) (rep (k+1) 2 u)) :=
  backward h.toCore.C1 (k+1) _ _

theorem twiceFlip (m k : Nat) (u : Word) :
    Run tm (W (m+1) k (1::u)) (W m (k+2) u) :=
  (left h _ _ u).trans (forward h.toCore.C2 (k+2) (stack 2 m) u)

theorem trip (m k : Nat) : Run tm (W (m+3) k []) (W m (k+5) []) := by
  have a := (reflect h (m+3) k).trans (flip h (m+2) k [1,1])
  exact (a.trans (twiceFlip h (m+1) (k+1) [1])).trans (twiceFlip h m (k+3) [])

theorem first (m : Nat) : Run tm (X 2 0 (m+2) []) (W m 6 []) := by
  let l := rep 1 1 (stack 2 (m+2))
  have a := (east h.A0 l []).trans (east h.toCore.C0 (2::l) [])
  have b := (west h.E0 (2::2::l) []).trans (west h.toCore.D2 (2::l) [1])
  have c := ((a.trans b).trans (east h.toCore.C2 l [1,1])).trans (twiceFlip h (m+1) 2 [1])
  exact c.trans (twiceFlip h m 4 [])

theorem finalTrip (k : Nat) : Run tm (W 1 k []) (X 2 (k+1) 5 [1]) := by
  have a := (reflect h 1 k).trans (flip h 0 k [1,1])
  exact (a.trans (left h 0 (k+1) [1])).trans (high2 h (k+1) [1])

theorem many (n k : Nat) : Run tm (W (3*n+1) k []) (X 2 (k+5*n+1) 5 [1]) := by
  induction n generalizing k with
  | zero => exact finalTrip h k
  | succ n ih =>
    rw [show 3*(n+1)+1=3*n+1+3 by omega,show k+5*(n+1)+1=k+5+5*n+1 by omega]
    exact (trip h _ _).trans (ih _)

theorem bridge (n : Nat) : Run tm (X 2 0 (3*n+3) []) (X 2 (5*(n+1)+2) 5 [1]) := by
  rw [show 5*(n+1)+2=6+5*n+1 by omega]
  exact (first h (3*n+1)).trans (many h n 6)

end BB.TwentyTwo.Third
