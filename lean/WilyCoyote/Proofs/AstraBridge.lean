import WilyCoyote.Proofs.AstraCorrect
import WilyCoyote.Proofs.AstraIncoming
/-!
# Ported from GPT-6.3 Astra, "Wily Coyote: an explicit window for the first signal"
(busy-beaver-results-2026-12-13, auxiliary/wily/Bridge.lean). Unchanged except for
import paths, removed `#print axioms` lines and `Nat.strongRecOn` for Lean 4.36.
-/
namespace WilyCoyote.Review
open Sym Targets

inductive Scan : Signal → Nat → Prop
 | a : Scan (.arrive 0) 0
 | b : Scan (.arrive 1) 1
 | c : Scan (.arrive 2) 2
 | d : Scan .died 3
 | e : Scan .none 3

theorem scanPres {s : Signal} {a : Nat} (hs : Scan s a) (v : Sym) (h : v ≠ s0) :
    Scan (cellStep v s).2 (dangerStep a v) := by
  cases hs <;> cases v <;> first | contradiction | exact Scan.a | exact Scan.b | exact Scan.c | exact Scan.d | exact Scan.e

theorem front {s : Signal} {a : Nat} (hs : Scan s a) (w : List Sym) (hw : clean w) :
    Scan (inc s w w.length) (w.foldl dangerStep a) := by
  induction w generalizing a s with
  | nil => exact hs
  | cons v t ih =>
    exact ih (scanPres hs _ (hw v (by simp))) (fun z hz => hw z (by simp [hz]))

theorem safeTail {s : Signal} {a : Nat} (hs : Scan s a) (w : List Sym) (hw : clean w)
    (safe : w.foldl dangerStep a ≠ 2) :
    (∀ i, (out s w).length ≤ i → inc s w i = .none) ∧
    (∀ i, (cellStep (w.getD i s0) (inc s w i)).2 = inc s w (i+1)) := by
  induction w generalizing a s with
  | nil =>
    cases hs with
    | c => exact (safe rfl).elim
    | a | b | d | e =>
      constructor
      · intro i hi
        match i with
        | 0 | 1 | 2 | 3 | j+4 => first | rfl | exact (by contradiction) | exact (by cases hi)
      · intro i
        match i with
        | 0 | 1 | 2 | 3 | j+4 => rfl
  | cons v t ih =>
    have hv : v ≠ s0 := hw v (by simp)
    have ht : clean t := fun z hz => hw z (by simp [hz])
    have r := ih (scanPres hs v hv) ht safe
    constructor
    · intro i hi
      rw [outCons hv] at hi
      cases i with
      | zero => simp at hi
      | succ i => exact r.1 i (Nat.le_of_succ_le_succ hi)
    · intro i
      cases i with
      | zero => cases t <;> rfl
      | succ i => exact r.2 i

theorem lengthStep (n : Nat) : (cellIter n).length ≤ (cellIter (n+1)).length := by
  have a := cleanOut _ (cellGood n).1 (.arrive 0)
  have b := cPreserve _ a.1
  exact b.2.symm ▸ a.2

theorem monotoneLength {m n : Nat} (h : m ≤ n) : (cellIter m).length ≤ (cellIter n).length := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (lengthStep _)

def CounterSafe := ∀ n, ¬ Dangerous (cellIter n)

theorem noDanger (ok : CellsSafe) : CounterSafe := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hd
    have hf : Scan (signal (cellIter n).length n) 2 := hd ▸ front Scan.a _ (cellGood n).1
    apply ok _ n (cellGood n).2
    · intro m hm
      have hw := (cellGood m).1
      have hp := safeTail Scan.a _ hw (ih m hm)
      have he := cPreserve _ (cleanOut _ hw (.arrive 0)).1
      apply hp.1
      exact Nat.le_trans (Nat.le_of_eq he.2.symm) (monotoneLength hm)
    · generalize signal (cellIter n).length n = s at hf ⊢
      cases hf
      rfl

theorem recover (ok : CounterSafe) : FullPropagation := by
  intro k n hk
  rw [cellOut, ← valueLaw k n hk]
  exact ((safeTail Scan.a _ (cellGood n).1 (ok n)).2 k).symm

theorem wcEquiv : FullPropagation ↔ CellsSafe :=
  ⟨recurrenceImpliesSafety, fun ok => recover (noDanger ok)⟩

theorem pathOfSafe (law : CellsTickCorrect) (ok : CounterSafe) :
    ∀ n, tickIter n = cellIter n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tickIter, cellIter, ih, law _ (cellGood n).1 (ok n)]

theorem bridge : IteratesSafeFromCells := by
  intro law ok n
  have h := noDanger ok
  rw [pathOfSafe law h n]
  exact h n

theorem converse (ok : IteratesSafe) : FullPropagation := by
  apply recover
  intro n
  have h : cellIter n = tickIter n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have safe : ¬ Dangerous (cellIter n) := ih.symm ▸ ok n
      rw [tickIter,cellIter,cellsCorrect _ (cellGood n).1 safe,ih]
  rw [h]
  exact ok n

theorem allEquiv : FullPropagation ↔ IteratesSafe :=
  ⟨fun law => bridge cellsCorrect (recurrenceImpliesSafety law), converse⟩
end WilyCoyote.Review
