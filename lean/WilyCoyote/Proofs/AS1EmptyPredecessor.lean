import WilyCoyote.Targets
import WilyCoyote.Lemmas

/-! Backward predecessor classification for A,s1 with empty right. -/

namespace WilyCoyote.Solved
open Sym St

theorem a_s1_empty_pred (d c : Config) (p q : Int)
    (h : stepP (d, q) = some (c, p))
    (hA : c.state = A) (h1 : c.head = s1) (hr : c.right = []) :
    (d.state = A ∧ d.head = s2 ∧ d.right = [] ∧ p = q - 1) ∨
    (d.state = B ∧ d.head = s1 ∧ d.right = [s1] ∧ p = q + 1) ∨
    (d.state = C ∧ d.head = s2 ∧ d.right = [s1] ∧ p = q + 1) := by
  rcases d with ⟨s, l, x, r⟩
  rcases c with ⟨cs, cl, cx, cr⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, step, coyote, move] at h hA h1 hr ⊢
  all_goals
    rcases h with ⟨hcfg, hp⟩
    rcases hcfg with ⟨hcs, hcl, hcx, hcr⟩
    subst cs
    subst cl
    subst cx
    subst cr
    simp_all
end WilyCoyote.Solved
