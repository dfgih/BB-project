import Q22End
namespace BB.TwentyTwo.Third
def Good (x : Nat) := x%2=1 ∧ x%3=1
theorem twice (n x : Nat) : iter (P 0) n x=x+2*n := by
  induction n generalizing x with
  | zero => simp [iter]
  | succ n ih => rw [iter_add,ih];change x+2+2*n=x+2*(n+1);omega
theorem pOne (x : Nat) : P 1 x=2*x+3 := by
  change iter (P 0) (x+1) 1=_
  rw [twice]
  omega
theorem even (n x : Nat) (g : Good x) : Good (iter (P 1) (2*n) x) := by
  induction n generalizing x with
  | zero => exact g
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,iter_add,iter_add]
    apply ih
    change Good (P 1 (P 1 x))
    rw [pOne,pOne]
    unfold Good at *
    omega
theorem keep (f : Nat → Nat) (h : ∀ x,x%2=1 → Good (f x))
    (x n : Nat) (hx : x%2=1) : Good (iter f (n+1) x) := by
  induction n generalizing x with
  | zero => exact h x hx
  | succ n ih =>
    rw [iter_add]
    exact ih _ (h _ hx).1
theorem goodP (k x : Nat) (hx : x%2=1) : Good (P (k+2) x) := by
  induction k generalizing x with
  | zero =>
    change Good (iter (P 1) (x+1) 1)
    rw [show x+1=2*(x/2+1) by omega]
    exact even _ _ ⟨rfl,rfl⟩
  | succ k ih => exact keep _ ih _ _ rfl
theorem goodFallP (k x : Nat) (hx : x%2=1) : Good (fall P (k+2) x + 2) := by
  induction k generalizing x with
  | zero =>
    change Good (P 1 (P 2 x) + 2)
    rw [pOne]
    have e : Good (P 2 x) := goodP 0 x hx
    unfold Good at *
    omega
  | succ k ih => exact ih _ (goodP (k+1) _ hx).1
theorem goodY (k x : Nat) (hx : x%2=1) : Good (Y k x) := by
  induction k generalizing x with
  | zero =>
    obtain ⟨m,rfl⟩ : ∃ m,x=m+1 := ⟨x-1,by omega⟩
    exact goodFallP m 1 rfl
  | succ k ih => exact keep _ ih _ _ rfl
theorem goodFallY (k x : Nat) (hx : x%2=1) : Good (fall Y (k+1) x) := by
  induction k generalizing x with
  | zero => exact goodY 1 _ hx
  | succ k ih => exact ih _ (goodY _ _ hx).1
theorem goodM : Good M := goodFallY 20 3 rfl

end BB.TwentyTwo.Third
