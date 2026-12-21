import WilyCoyote.Proofs.AstraRecurrence
/-!
# Ported from GPT-6.3 Astra, "Wily Coyote: an explicit window for the first signal"
(busy-beaver-results-2026-12-13, auxiliary/wily/CellBase.lean). Unchanged except for
import paths, removed `#print axioms` lines and `Nat.strongRecOn` for Lean 4.36.
-/
namespace WilyCoyote.Review
open Sym Targets

def clean (w : List Sym) := ∀ z ∈ w, z ≠ s0

def trim (l : List Sym) := (l.reverse.dropWhile (· == s0)).reverse

theorem trimCons {a : Sym} (ha : a ≠ s0) (t : List Sym) :
    trim (a :: t) = a :: trim t := by
  unfold trim
  rw [List.reverse_cons, List.dropWhile_append]
  generalize (List.dropWhile (fun x => x == s0) t.reverse) = u
  cases u <;> cases a <;> first | contradiction | simp

theorem stays {v : Sym} (hv : v ≠ s0) (s : Signal) : (cellStep v s).1 ≠ s0 := by
  cases v with
  | s0 => contradiction
  | s1 | s2 =>
    cases s with
    | arrive k | make k =>
      match k with
      | 0 | 1 | 2 | 3 | n+4 => intro h; cases h
    | _ => intro h; cases h

def out (s : Signal) (w : List Sym) := trim (runCells s (padded w)).1
def inc (s : Signal) (w : List Sym) (i : Nat) := (runCells s (padded w)).2.getD i .none

theorem outCons {v : Sym} (hv : v ≠ s0) (s : Signal) (t : List Sym) :
    out s (v::t) = (cellStep v s).1 :: out (cellStep v s).2 t := by
  exact trimCons (stays hv s) (runCells (cellStep v s).2 (padded t)).1

theorem cleanOut (w : List Sym) (hw : clean w) (s : Signal) :
    clean (out s w) ∧ w.length ≤ (out s w).length := by
  induction w generalizing s with
  | nil =>
    cases s with
    | arrive k | make k =>
      match k with
      | 0 | 1 | 2 | 3 | n+4 => simp [clean, out, trim, padded, runCells, cellStep]
    | _ => simp [clean, out, trim, padded, runCells, cellStep]
  | cons a t ih =>
    have ha : a ≠ s0 := hw a (by simp)
    have ht : clean t := fun z hz => hw z (by simp [hz])
    rw [outCons ha]
    have hp := ih ht (cellStep a s).2
    constructor
    · intro z hz
      rcases List.mem_cons.mp hz with h|h
      · rw [h]; exact stays ha s
      · exact hp.1 _ h
    · exact Nat.succ_le_succ hp.2

theorem cPreserve (w : List Sym) (hw : clean w) :
    clean (cStep w) ∧ (cStep w).length = w.length := by
  match w with
  | [] | [_] => exact ⟨hw,rfl⟩
  | a::b::t =>
    have hb := hw b (by simp)
    have ht : clean t := fun z h => hw z (by simp [h])
    cases b <;> first | contradiction | simp [cStep,flipSym,clean] at ht ⊢; assumption

theorem cellGood (n : Nat) : clean (cellIter n) ∧ 3 ≤ (cellIter n).length := by
  induction n with
  | zero => simp [cellIter,clean]
  | succ n ih =>
    have a := cleanOut _ ih.1 (.arrive 0)
    have b := cPreserve _ a.1
    exact ⟨b.1,b.2.symm ▸ Nat.le_trans ih.2 a.2⟩
end WilyCoyote.Review
