import WilyCoyote.Targets
import WilyCoyote.Lemmas

/-! Three-step and four-step checkpoint rewrites for isolated B-visits. -/

namespace WilyCoyote.Solved
open Sym St

theorem b_visit_11 (l : List Sym) (u : List Sym) :
    run coyote 3 ⟨B, l, s1, s1 :: u⟩ = some ⟨B, s1 :: l, s2, u⟩ := by
  rfl

theorem b_visit_12 (l : List Sym) (u : List Sym) :
    run coyote 3 ⟨B, l, s1, s2 :: u⟩ = some ⟨B, s1 :: l, s1, u⟩ := by
  rfl

theorem b_visit_21 (l : List Sym) (u : List Sym) :
    run coyote 4 ⟨B, l, s2, s1 :: u⟩ =
      some ⟨B, s1 :: s2 :: l, u.headD s0, u.tail⟩ := by
  cases u <;> simp [run, step, coyote, move]

/-! Danger is preserved by each checkpoint rewrite, so a successful visit can be
    shortened while keeping the acceptance status of the zero-free word. -/

theorem dangerous_11_iff (u : List Sym) :
    Dangerous (s1 :: s1 :: u) ↔ Dangerous (s2 :: u) := by
  unfold Dangerous dangerRun
  simp [dangerStep]

theorem dangerous_12_iff (u : List Sym) :
    Dangerous (s1 :: s2 :: u) ↔ Dangerous (s1 :: u) := by
  unfold Dangerous dangerRun
  simp [dangerStep]

theorem dangerous_21_iff (u : List Sym) :
    Dangerous (s2 :: s1 :: u) ↔ dangerRun u = 2 := by
  unfold Dangerous dangerRun
  simp [dangerStep]

theorem dangerous_visit21_word (u : List Sym) (hu : u ≠ []) :
    Dangerous (u.headD s0 :: u.tail) ↔ Dangerous u := by
  cases u with
  | nil => contradiction
  | cons b t => rfl

/-! The same rewrites at the `runP` level, with tracked positions.  A B-visit
    checkpoint moves the head right by one cell (two for the 2-1 rewrite). -/

theorem b_visit_11_runP (l u : List Sym) (p : Int) :
    runP 3 (⟨B, l, s1, s1 :: u⟩, p) = some (⟨B, s1 :: l, s2, u⟩, p + 1) := by
  simp [runP, stepP, coyote, move]

theorem b_visit_12_runP (l u : List Sym) (p : Int) :
    runP 3 (⟨B, l, s1, s2 :: u⟩, p) = some (⟨B, s1 :: l, s1, u⟩, p + 1) := by
  simp [runP, stepP, coyote, move]

theorem b_visit_21_runP (l u : List Sym) (p : Int) :
    runP 4 (⟨B, l, s2, s1 :: u⟩, p) =
      some (⟨B, s1 :: s2 :: l, u.headD s0, u.tail⟩, p + 2) := by
  cases u <;> simp [runP, stepP, coyote, move] <;> omega

theorem dangerous_s2 : Dangerous [s2] := by
  unfold Dangerous dangerRun
  simp [dangerStep]

theorem not_dangerous_s1 : ¬ Dangerous [s1] := by
  unfold Dangerous dangerRun
  simp [dangerStep]

theorem not_dangerous_s2s1 : ¬ Dangerous [s2, s1] := by
  unfold Dangerous dangerRun
  simp [dangerStep]

theorem dangerous_21_transfer (u : List Sym) (hu : u ≠ []) :
    Dangerous (s2 :: s1 :: u) ↔ Dangerous u := by
  unfold Dangerous dangerRun at *
  cases u with
  | nil => contradiction
  | cons b t =>
      cases b with
      | s0 => simp [dangerStep]
      | s1 => simp [dangerStep]
      | s2 => simp [dangerStep]
theorem no_target_b11_short (u : List Sym) (p0 : Int) : ∀ k c p,
    k < 3 → runP k (⟨B, [], s1, s1 :: u⟩, p0) = some (c, p) →
    ¬ (c.state = B ∧ c.right = [] ∧ c.head = s2) := by
  intro k c p hk h ht
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;>
    simp [runP, stepP, coyote, move] at h <;>
    rcases h with ⟨rfl, rfl⟩ <;> simp at ht

theorem no_target_b12_short (u : List Sym) (p0 : Int) : ∀ k c p,
    k < 3 → runP k (⟨B, [], s1, s2 :: u⟩, p0) = some (c, p) →
    ¬ (c.state = B ∧ c.right = [] ∧ c.head = s2) := by
  intro k c p hk h ht
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl <;>
    simp [runP, stepP, coyote, move] at h <;>
    rcases h with ⟨rfl, rfl⟩ <;> simp at ht

theorem no_target_b21_short (u : List Sym) (p0 : Int) : ∀ k c p,
    k < 4 → runP k (⟨B, [], s2, s1 :: u⟩, p0) = some (c, p) →
    ¬ (c.state = B ∧ c.right = [] ∧ c.head = s2) := by
  intro k c p hk h ht
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl | rfl | rfl <;>
    simp [runP, stepP, coyote, move] at h <;>
    rcases h with ⟨rfl, rfl⟩ <;> simp at ht

end WilyCoyote.Solved
