import WilyCoyote.Proofs.AstraCellBase
/-!
# Ported from GPT-6.3 Astra, "Wily Coyote: an explicit window for the first signal"
(busy-beaver-results-2026-12-13, auxiliary/wily/Incoming.lean). Unchanged except for
import paths, removed `#print axioms` lines and `Nat.strongRecOn` for Lean 4.36.
-/
namespace WilyCoyote.Review
open Sym Targets

def value (k n : Nat) := (cellIter n).getD k s0

theorem outRead (w : List Sym) (hw : clean w) (s : Signal) (i : Nat) :
    (out s w).getD i s0 = (cellStep (w.getD i s0) (inc s w i)).1 := by
  induction w generalizing s i with
  | nil =>
    cases s with
    | arrive k | make k =>
      match k with
      | 0 | 1 | 2 | 3 | n+4 => match i with
        | 0 | 1 | 2 | 3 | j+4 => rfl
    | _ => match i with
      | 0 | 1 | 2 | 3 | j+4 => rfl
  | cons a w ih =>
    have ha := hw a (by simp)
    have ht : clean w := fun z h => hw z (by simp [h])
    rw [outCons ha]
    cases i with
    | zero => rfl
    | succ i => exact ih ht (cellStep a s).2 i

theorem largeC (w : List Sym) (i : Nat) (hi : 2 ≤ i) :
    (cStep w).getD i s0 = w.getD i s0 := by
  match w with
  | [] | [_] => rfl
  | a::b::t =>
    match i with
    | 0 | 1 => omega
    | j+2 => rfl

theorem valueStep (k n : Nat) (hk : 2 ≤ k) :
    value k (n+1) = (cellStep (value k n) (signal k n)).1 :=
  (largeC (out (.arrive 0) (cellIter n)) k hk).trans
    (outRead (cellIter n) (cellGood n).1 (.arrive 0) k)

theorem valueLaw (k n : Nat) (hk : 3 ≤ k) :
    value k n = cellVal (fun m => signal k m) n := by
  induction n with
  | zero => match k with
    | 0 | 1 | 2 => omega
    | j+3 => rfl
  | succ n ih =>
    rw [valueStep k n (by omega), ih, cellVal]

theorem incLocal (w : List Sym) (s : Signal) (k : Nat) (h : k+1 < w.length+4) :
    inc s w (k+1) = (cellStep (w.getD k s0) (inc s w k)).2 := by
  induction w generalizing s k with
  | nil =>
    simp only [List.length_nil] at h
    match k with
    | 0 | 1 | 2 => rfl
    | j+3 => omega
  | cons a w ih =>
    cases k with
    | zero => cases w <;> rfl
    | succ k => exact ih (cellStep a s).2 k (by simp at h; omega)

theorem incFar (w : List Sym) (s : Signal) (k : Nat) (h : w.length+4 ≤ k) :
    inc s w k = .none := by
  induction w generalizing s k with
  | nil =>
    match k with
    | 0 | 1 | 2 | 3 => simp at h
    | j+4 => rfl
  | cons a w ih =>
    cases k with
    | zero => omega
    | succ k => exact ih (cellStep a s).2 k (by simp at h; omega)

theorem guarded (k n : Nat) (hk : 3 ≤ k) :
    signal (k+1) n = if k+1 < (cellIter n).length + 4
      then cellOut (fun m => signal k m) n else .none := by
  split
  · rename_i h
    rw [cellOut, ←valueLaw k n hk]
    exact incLocal (cellIter n) (.arrive 0) k h
  · rename_i h
    exact incFar (cellIter n) (.arrive 0) _ (by omega)
end WilyCoyote.Review
