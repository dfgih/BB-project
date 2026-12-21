import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.LeftRegionAlternates
import WilyCoyote.Proofs.BS0EmptyPredecessor

/-! Lifting the B,s0 empty-right predecessor to runP. -/

namespace WilyCoyote.Solved
open Sym St

theorem b_s0_empty_pred_run (w : List Sym) (k : Nat) (c : Config) (p : Int)
    (hk : 1 ≤ k)
    (h : runP k (⟨B, [], w.head?.getD s0, w.tail⟩, 1) = some (c, p))
    (hB : c.state = B) (h0 : c.head = s0) (hr : c.right = []) :
    ∃ d q, runP (k - 1) (⟨B, [], w.head?.getD s0, w.tail⟩, 1) = some (d, q) ∧
      stepP (d, q) = some (c, p) ∧
      d.state = A ∧ d.head = s0 ∧ (d.right = [] ∨ d.right = [s0]) ∧ p = q + 1 := by
  rw [← Nat.sub_add_cancel hk] at h
  rw [runP_succ_last] at h
  cases hprev : runP (k - 1) (⟨B, [], w.head?.getD s0, w.tail⟩, 1) with
  | none => simp [hprev] at h
  | some b =>
      rcases b with ⟨d, q⟩
      simp only [hprev, Option.bind_some] at h
      refine ⟨d, q, rfl, h, ?_⟩
      exact b_s0_empty_pred d c p q h hB h0 hr
end WilyCoyote.Solved
