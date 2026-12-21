import WilyCoyote.Targets
/-!
# Ported from GPT-6.3 Astra, "Wily Coyote: an explicit window for the first signal"
(busy-beaver-results-2026-12-13, auxiliary/wily/Recurrence.lean). Unchanged except for
import paths, removed `#print axioms` lines and `Nat.strongRecOn` for Lean 4.36.
-/

namespace WilyCoyote.Review
open Sym Targets

/-- The unguarded formula at 2c3da09f, distinct from WC-142 at bb8757e0. -/
def FullPropagation : Prop :=
  ∀ k n, 3 ≤ k → signal (k + 1) n = cellOut (fun m => signal k m) n

theorem beyond (xs : List Signal) (i : Nat) (h : xs.length ≤ i) :
    xs.getD i .none = .none := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons v xs ih =>
    cases i with
    | zero => simp at h
    | succ i => exact ih i (Nat.le_of_succ_le_succ h)

theorem blankBefore (s : Nat → Signal) (n : Nat) (prior : ∀ m < n, s m = .none) :
    cellVal s n = s0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cellVal, ih (fun m hm => prior m (Nat.lt_succ_of_lt hm)), prior n (Nat.lt_succ_self n)]
    rfl

theorem noHaltOfRecurrence (law : FullPropagation) (k n : Nat) (hk : 3 ≤ k) :
    signal k n ≠ .halt := by
  intro got
  have spread : ∀ i, signal (k + i) n = .halt := by
    intro i
    induction i with
    | zero => exact got
    | succ i ih =>
      rw [← Nat.add_assoc, law (k+i) n (by omega), cellOut]
      simp only [ih]
      cases cellVal (fun m => signal (k+i) m) n <;> rfl
  let xs := (runCells (.arrive 0) (padded (cellIter n))).2
  have h : xs.getD (k + xs.length) .none = .halt := spread xs.length
  rw [beyond xs _ (by omega)] at h
  contradiction

theorem recurrenceImpliesSafety (law : FullPropagation) : CellsSafe := by
  intro k n hk prior bad
  apply noHaltOfRecurrence law (k+1) n (by omega)
  rw [law k n hk, cellOut]
  rw [blankBefore (fun m => signal k m) n prior]
  simp only [bad]
  rfl

end WilyCoyote.Review
