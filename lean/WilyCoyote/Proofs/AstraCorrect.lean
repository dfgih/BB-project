import WilyCoyote.Proofs.AstraCellBase
/-!
# Ported from GPT-6.3 Astra, "Wily Coyote: an explicit window for the first signal"
(busy-beaver-results-2026-12-13, auxiliary/wily/Correct.lean). Unchanged except for
import paths, removed `#print axioms` lines and `Nat.strongRecOn` for Lean 4.36.
-/
namespace WilyCoyote.Review
open Sym Targets
theorem passNone (w : List Sym) (hw : clean w) : out .none w = w := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    have hv := hw v (by simp)
    have ht : clean w := fun z h => hw z (by simp [h])
    rw [outCons hv]
    simpa only [cellStep] using congrArg (List.cons v) (ih ht)

theorem passDied (v : Sym) (t : List Sym) (h : clean (v::t)) :
    out .died (v::t) = flipSym v :: t := by
  have hv := h v (by simp)
  have ht : clean t := fun z hz => h z (by simp [hz])
  rw [outCons hv]
  cases v <;> first | contradiction | exact congrArg (List.cons _) (passNone _ ht)

theorem passAux (w : List Sym) (hw : clean w) (hn : w ≠ []) (a : Nat) (ha : a ≤ 2)
    (safe : w.foldl dangerStep a ≠ 2) : out (.arrive a) w = visitAux a w := by
  induction w generalizing a with
  | nil => contradiction
  | cons v w ih =>
    have hv := hw v (by simp)
    have ht : clean w := fun z h => hw z (by simp [h])
    rw [List.foldl_cons] at safe
    have casesA : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    cases w with
    | nil =>
      rcases casesA with rfl|rfl|rfl <;> cases v <;>
        first | contradiction | rfl | exact (safe rfl).elim
    | cons y t =>
      have h := fun (le : dangerStep a v ≤ 2) => ih ht (by simp) _ le safe
      rw [outCons hv]
      rcases casesA with rfl|rfl|rfl <;> cases v <;>
        first | contradiction | exact congrArg (List.cons _) (h (by decide))
              | exact congrArg (List.cons _) (passDied _ _ ht)

theorem cellsCorrect : CellsTickCorrect := by
  intro w hw hs
  by_cases h : w = []
  · subst w; rfl
  · exact congrArg cStep (passAux w hw h 0 (Nat.zero_le _) hs)
end WilyCoyote.Review
