import WilyCoyote.Targets
import WilyCoyote.Lemmas
namespace WilyCoyote.Solved
open Sym St

private theorem b_s2s2_nil_7 (p0 : Int) :
    ∃ f, runP 7 (⟨B, [], s2, [s2]⟩, p0) = some (f, p0 - 1) := by
  refine ⟨⟨A, [], s0, s1 :: s1 :: s2 :: s2 :: []⟩, ?_⟩
  simp [runP, stepP, coyote, move]

theorem no_target_s2s2_nil (p0 : Int) : ∀ k c p,
    runP k (⟨B, [], s2, [s2]⟩, p0) = some (c, p) →
    (∀ j ≤ k, ∀ d e, runP j (⟨B, [], s2, [s2]⟩, p0) = some (d, e) → p0 ≤ e) →
    ¬ (c.state = B ∧ c.right = [] ∧ c.head = s2) := by
  intro k c p h hsafe ht
  by_cases hk : 7 ≤ k
  · rcases b_s2s2_nil_7 p0 with ⟨f, hf⟩
    have hrun7 : runP 7 (⟨B, [], s2, [s2]⟩, p0) = some (f, p0 - 1) := hf
    have hp7 : p0 ≤ p0 - 1 := hsafe 7 hk f (p0 - 1) hrun7
    omega
  · have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [runP, stepP, coyote, move] at h <;>
      rcases h with ⟨rfl, rfl⟩ <;> simp at ht

private theorem b_s2s2_cons_5 (b : Sym) (t : List Sym) (bne : b ≠ s0) (p0 : Int) :
    ∃ f, runP 5 (⟨B, [], s2, s2 :: b :: t⟩, p0) = some (f, p0 - 1) := by
  cases b with
  | s0 => contradiction
  | s1 =>
      refine ⟨⟨A, [], s0, s1 :: s1 :: s2 :: t⟩, ?_⟩
      simp [runP, stepP, coyote, move]
  | s2 =>
      refine ⟨⟨A, [], s0, s1 :: s1 :: s1 :: t⟩, ?_⟩
      simp [runP, stepP, coyote, move]

theorem no_target_s2s2_cons (b : Sym) (t : List Sym) (bne : b ≠ s0) (p0 : Int) : ∀ k c p,
    runP k (⟨B, [], s2, s2 :: b :: t⟩, p0) = some (c, p) →
    (∀ j ≤ k, ∀ d e, runP j (⟨B, [], s2, s2 :: b :: t⟩, p0) = some (d, e) → p0 ≤ e) →
    ¬ (c.state = B ∧ c.right = [] ∧ c.head = s2) := by
  cases b with
  | s0 => contradiction
  | s1 =>
      have hbne := bne
      simp at bne
      intro k c p h hsafe ht
      by_cases hk : 5 ≤ k
      · rcases b_s2s2_cons_5 s1 t hbne p0 with ⟨f, hf⟩
        have hp5 : p0 ≤ p0 - 1 := hsafe 5 hk f (p0 - 1) hf
        omega
      · have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hk' with rfl | rfl | rfl | rfl | rfl <;>
          simp [runP, stepP, coyote, move] at h <;>
          rcases h with ⟨rfl, rfl⟩ <;> simp at ht
  | s2 =>
      have hbne := bne
      simp at bne
      intro k c p h hsafe ht
      by_cases hk : 5 ≤ k
      · rcases b_s2s2_cons_5 s2 t hbne p0 with ⟨f, hf⟩
        have hp5 : p0 ≤ p0 - 1 := hsafe 5 hk f (p0 - 1) hf
        omega
      · have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hk' with rfl | rfl | rfl | rfl | rfl <;>
          simp [runP, stepP, coyote, move] at h <;>
          rcases h with ⟨rfl, rfl⟩ <;> simp at ht

private theorem b_s1_nil_13 (p0 : Int) :
    ∃ f, runP 13 (⟨B, [], s1, []⟩, p0) = some (f, p0 - 1) := by
  refine ⟨⟨A, [], s0, s2 :: s1 :: s1 :: s2 :: s2 :: []⟩, ?_⟩
  simp [runP, stepP, coyote, move]

theorem no_target_s1_nil (p0 : Int) : ∀ k c p,
    runP k (⟨B, [], s1, []⟩, p0) = some (c, p) →
    (∀ j ≤ k, ∀ d e, runP j (⟨B, [], s1, []⟩, p0) = some (d, e) → p0 ≤ e) →
    ¬ (c.state = B ∧ c.right = [] ∧ c.head = s2) := by
  intro k c p h hsafe ht
  by_cases hk : 13 ≤ k
  · rcases b_s1_nil_13 p0 with ⟨f, hf⟩
    have hp13 : p0 ≤ p0 - 1 := hsafe 13 hk f (p0 - 1) hf
    omega
  · have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [runP, stepP, coyote, move] at h <;>
      rcases h with ⟨rfl, rfl⟩ <;> simp at ht

private theorem b_s2s1_7 (p0 : Int) :
    ∃ f, runP 7 (⟨B, [], s2, [s1]⟩, p0) = some (f, p0 - 1) := by
  refine ⟨⟨A, [], s0, s1 :: s2 :: s2 :: []⟩, ?_⟩
  simp [runP, stepP, coyote, move]

theorem no_target_s2s1 (p0 : Int) : ∀ k c p,
    runP k (⟨B, [], s2, [s1]⟩, p0) = some (c, p) →
    (∀ j ≤ k, ∀ d e, runP j (⟨B, [], s2, [s1]⟩, p0) = some (d, e) → p0 ≤ e) →
    ¬ (c.state = B ∧ c.right = [] ∧ c.head = s2) := by
  intro k c p h hsafe ht
  by_cases hk : 7 ≤ k
  · rcases b_s2s1_7 p0 with ⟨f, hf⟩
    have hp7 : p0 ≤ p0 - 1 := hsafe 7 hk f (p0 - 1) hf
    omega
  · have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [runP, stepP, coyote, move] at h <;>
      rcases h with ⟨rfl, rfl⟩ <;> simp at ht
