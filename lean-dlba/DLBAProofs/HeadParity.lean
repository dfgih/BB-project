import DLBAParity.Lemmas
/-!
# DP-016 `HeadParity`

After `t` steps from the busy beaver start (head on cell 1) the head is on a cell of the
parity of `t + 1`.

Proof. A step that succeeds moves the head by exactly one cell, to the right or to the
left. So after `t` steps from any configuration the head cell has changed by `t` modulo 2
(induction on `t`). The start has the head on cell 1.

The model is `DLBAParity/Machine.lean` of the OpenBeaver library; the question comes from
opfromthestart (https://github.com/gamer6969795/BB-project).
-/
namespace DLBAParity.Solved
open DLBAParity

/-- A step moves the head one cell right or one cell left. -/
theorem hp_step_head {q : Nat} (M : Machine q) (c d : Config q) (h : step M c = some d) :
    d.head = c.head + 1 ∨ d.head + 1 = c.head := by
  unfold step at h
  rcases hδ : M.δ c.state (read c) with _ | ⟨q', s, dir⟩
  · simp [hδ] at h
  · simp only [hδ] at h
    split at h
    all_goals (try (simp at h; done))
    all_goals
      split at h <;> simp at h <;> subst h <;> simp <;> omega

theorem hp_run_head {q : Nat} (M : Machine q) :
    ∀ (t : Nat) (c d : Config q), run M t c = some d → d.head % 2 = (c.head + t) % 2 := by
  intro t
  induction t with
  | zero =>
    intro c d h
    simp only [run, Option.some.injEq] at h
    subst h
    simp
  | succ t ih =>
    intro c d h
    change (step M c).bind (run M t) = some d at h
    cases hs : step M c with
    | none => simp [hs] at h
    | some e =>
      simp only [hs, Option.bind_some] at h
      have h1 := ih e d h
      have h2 := hp_step_head M c e hs
      omega

theorem HeadParity : Targets.HeadParity := by
  intro n h M t c hrun
  have h1 := hp_run_head M t _ c hrun
  have h2 : (bbStart n h).head = 1 := rfl
  rw [h2] at h1
  omega

end DLBAParity.Solved
