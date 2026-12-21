import CrossBase
namespace BB.Cross
open Pairs (Run east west backward forward stay)
variable {tm : TM} (h : Twelve tm)
include h
theorem descend (p k : Nat) (u : Word) :
    Run tm (X p k (3::u)) (Y (G k p) u) := by
  induction k generalizing p with
  | zero => exact (west h.B3 (1::rep p 2 []) u).trans (base h.toEight p 3 u)
  | succ k ih =>
    exact (west h.B3 (rep (k+2) 1 (rep p 2 [])) u).trans
      ((reduce h.toEight (calls h.toEight k) p 3 u).trans (ih _))

theorem mirrors (n j : Nat) (l u : Word) :
    Run tm (L C (rep n 2 l) (rep j 2 (3::u))) (L C l (rep (j+n) 2 (3::u))) := by
  induction n generalizing j with
  | zero => exact stay _
  | succ n ih =>
    have t := ih (j+1)
    rw [show j+1+n=j+(n+1) by omega] at t
    let w := rep n 2 l
    exact (forward h.C2 (j+1) w (3::u)).trans
      ((west h.C3 (rep (j+1) 1 w) u).trans ((backward h.C1 (j+1) w (3::u)).trans t))

theorem one (p : Nat) (u : Word) : Run tm (Y p (3::u)) (Y (Z p) u) := by
  have a := (east h.A3 (rep p 2 []) (3::u)).trans (west h.D3 _ u)
  have b := mirrors h (p+1) 0 [] u
  rw [Nat.zero_add] at b
  have d : Run tm (L C [] (rep (p+1) 2 (3::u))) (R A [2,2] (rep (p+1) 2 (3::u))) := by
    exact ⟨3,by simp [L,R,Pairs.left,Pairs.right,mkCfgR,Reaches,steps,step,h.C0,h.A0,cons0,rep]⟩
  exact (((a.trans b).trans d).trans (start h.toEight 2 p (3::u))).trans (descend h 2 p u)
theorem batch (n p : Nat) (u : Word) :
    Run tm (Y p (rep n 3 u)) (Y (iter Z n p) u) := by
  induction n generalizing p with
  | zero => exact stay _
  | succ n ih =>
    rw [iter_add]
    exact (one h p (rep n 3 u)).trans (ih _)

end BB.Cross
