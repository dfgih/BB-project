import WilyCoyote.Targets
import WilyCoyote.Lemmas

/-! More backward predecessor classifications for the WC-106 chain. -/

namespace WilyCoyote.Solved
open Sym St

theorem c_s2_s1_pred (d c : Config) (p q : Int)
    (h : stepP (d, q) = some (c, p))
    (hC : c.state = C) (h2 : c.head = s2) (hr : c.right = [s1]) :
    d.state = B ∧ d.head = s2 ∧ d.right = [s2, s1] ∧ p = q + 1 := by
  rcases d with ⟨s, l, x, r⟩
  rcases c with ⟨cs, cl, cx, cr⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move] at h hC h2 hr ⊢
  all_goals
    rcases h with ⟨hcfg, hp⟩
    rcases hcfg with ⟨hcs, hcl, hcx, hcr⟩
    subst cs
    subst cl
    subst cx
    subst cr
    simp_all

theorem c_s1_s2_pred (d c : Config) (p q : Int)
    (h : stepP (d, q) = some (c, p))
    (hC : c.state = C) (h1 : c.head = s1) (hr : c.right = [s2]) :
    d.state = B ∧ d.head = s2 ∧ d.right = [s1, s2] ∧ p = q + 1 := by
  rcases d with ⟨s, l, x, r⟩
  rcases c with ⟨cs, cl, cx, cr⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move] at h hC h1 hr ⊢
  all_goals
    rcases h with ⟨hcfg, hp⟩
    rcases hcfg with ⟨hcs, hcl, hcx, hcr⟩
    subst cs
    subst cl
    subst cx
    subst cr
    simp_all
end WilyCoyote.Solved
