import WilyCoyote.Targets
import WilyCoyote.Lemmas

/-! Backward predecessor classification for B,s0 with empty right. -/

namespace WilyCoyote.Solved
open Sym St

theorem b_s0_empty_pred (d c : Config) (p q : Int)
    (h : stepP (d, q) = some (c, p))
    (hB : c.state = B) (h0 : c.head = s0) (hr : c.right = []) :
    d.state = A ∧ d.head = s0 ∧ (d.right = [] ∨ d.right = [s0]) ∧ p = q + 1 := by
  rcases d with ⟨s, l, x, r⟩
  rcases c with ⟨cs, cl, cx, cr⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, step, coyote, move] at h hB h0 hr ⊢
  all_goals
    rcases h with ⟨hcfg, hp⟩
    rcases hcfg with ⟨hcs, hcl, hcx, hcr⟩
    subst cs
    subst cl
    subst cx
    subst cr
    simp_all
end WilyCoyote.Solved
