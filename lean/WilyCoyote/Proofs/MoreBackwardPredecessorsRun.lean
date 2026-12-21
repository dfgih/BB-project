import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.LeftRegionAlternates
import WilyCoyote.Proofs.AS1EmptyPredecessor
import WilyCoyote.Proofs.MoreBackwardPredecessors

/-! Lifting further backward predecessor classifications to runP. -/

namespace WilyCoyote.Solved
open Sym St

theorem a_s1_empty_pred_run (w : List Sym) (k : Nat) (c : Config) (p : Int)
    (hk : 1 ≤ k)
    (h : runP k (⟨B, [], w.head?.getD s0, w.tail⟩, 1) = some (c, p))
    (hA : c.state = A) (h1 : c.head = s1) (hr : c.right = []) :
    ∃ d q, runP (k - 1) (⟨B, [], w.head?.getD s0, w.tail⟩, 1) = some (d, q) ∧
      stepP (d, q) = some (c, p) ∧
      ((d.state = A ∧ d.head = s2 ∧ d.right = [] ∧ p = q - 1) ∨
       (d.state = B ∧ d.head = s1 ∧ d.right = [s1] ∧ p = q + 1) ∨
       (d.state = C ∧ d.head = s2 ∧ d.right = [s1] ∧ p = q + 1)) := by
  rw [← Nat.sub_add_cancel hk] at h
  rw [runP_succ_last] at h
  cases hprev : runP (k - 1) (⟨B, [], w.head?.getD s0, w.tail⟩, 1) with
  | none => simp [hprev] at h
  | some b =>
      rcases b with ⟨d, q⟩
      simp only [hprev, Option.bind_some] at h
      refine ⟨d, q, rfl, h, ?_⟩
      exact a_s1_empty_pred d c p q h hA h1 hr

theorem b_s1_s0s2_pred_run (w : List Sym) (k : Nat) (c : Config) (p : Int)
    (hk : 1 ≤ k)
    (h : runP k (⟨B, [], w.head?.getD s0, w.tail⟩, 1) = some (c, p))
    (hB : c.state = B) (h1 : c.head = s1) (hr : c.right = [s0, s2]) :
    ∃ d q, runP (k - 1) (⟨B, [], w.head?.getD s0, w.tail⟩, 1) = some (d, q) ∧
      stepP (d, q) = some (c, p) ∧
      d.state = A ∧ d.head = s0 ∧ d.right = [s1, s0, s2] ∧ p = q + 1 := by
  rw [← Nat.sub_add_cancel hk] at h
  rw [runP_succ_last] at h
  cases hprev : runP (k - 1) (⟨B, [], w.head?.getD s0, w.tail⟩, 1) with
  | none => simp [hprev] at h
  | some b =>
      rcases b with ⟨d, q⟩
      simp only [hprev, Option.bind_some] at h
      refine ⟨d, q, rfl, h, ?_⟩
      exact b_s1_s0s2_pred d c p q h hB h1 hr

theorem c_s2_s0s2_pred_run (w : List Sym) (k : Nat) (c : Config) (p : Int)
    (hk : 1 ≤ k)
    (h : runP k (⟨B, [], w.head?.getD s0, w.tail⟩, 1) = some (c, p))
    (hC : c.state = C) (h2 : c.head = s2) (hr : c.right = [s0, s2]) :
    ∃ d q, runP (k - 1) (⟨B, [], w.head?.getD s0, w.tail⟩, 1) = some (d, q) ∧
      stepP (d, q) = some (c, p) ∧
      ((d.state = C ∧ d.head = s1 ∧ d.right = [s2] ∧ p = q - 1) ∨
       (d.state = B ∧ d.head = s2 ∧ d.right = [s2, s0, s2] ∧ p = q + 1)) := by
  rw [← Nat.sub_add_cancel hk] at h
  rw [runP_succ_last] at h
  cases hprev : runP (k - 1) (⟨B, [], w.head?.getD s0, w.tail⟩, 1) with
  | none => simp [hprev] at h
  | some b =>
      rcases b with ⟨d, q⟩
      simp only [hprev, Option.bind_some] at h
      refine ⟨d, q, rfl, h, ?_⟩
      exact c_s2_s0s2_pred d c p q h hC h2 hr
end WilyCoyote.Solved
