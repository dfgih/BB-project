import WilyCoyote.Targets
import WilyCoyote.Lemmas

/-! Backward predecessor classification for A,s2 with empty right. -/

namespace WilyCoyote.Solved
open Sym St

theorem a_s2_empty_pred (d c : Config) (p q : Int)
    (h : stepP (d, q) = some (c, p))
    (hA : c.state = A) (h2 : c.head = s2) (hr : c.right = []) :
    ((d.state = B ∧ d.head = s1) ∨ (d.state = C ∧ d.head = s2)) ∧
    d.right = [s2] ∧ p = q + 1 := by
  rcases d with ⟨s, l, x, r⟩
  rcases c with ⟨cs, cl, cx, cr⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move] at h hA h2 hr ⊢
  all_goals
    rcases h with ⟨hcfg, hp⟩
    rcases hcfg with ⟨hcs, hcl, hcx, hcr⟩
    subst cs
    subst cl
    subst cx
    subst cr
    simp_all
end WilyCoyote.Solved
