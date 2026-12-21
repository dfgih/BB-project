import WilyCoyote.Targets
import WilyCoyote.Lemmas

/-! More backward predecessor classifications for the WC-106 analysis. -/

namespace WilyCoyote.Solved
open Sym St

theorem b_s1_s0s2_pred (d c : Config) (p q : Int)
    (h : stepP (d, q) = some (c, p))
    (hB : c.state = B) (h1 : c.head = s1) (hr : c.right = [s0, s2]) :
    d.state = A ∧ d.head = s0 ∧ d.right = [s1, s0, s2] ∧ p = q + 1 := by
  rcases d with ⟨s, l, x, r⟩
  rcases c with ⟨cs, cl, cx, cr⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move] at h hB h1 hr ⊢
  all_goals
    rcases h with ⟨hcfg, hp⟩
    rcases hcfg with ⟨hcs, hcl, hcx, hcr⟩
    subst cs
    subst cl
    subst cx
    subst cr
    simp_all

theorem c_s2_s0s2_pred (d c : Config) (p q : Int)
    (h : stepP (d, q) = some (c, p))
    (hC : c.state = C) (h2 : c.head = s2) (hr : c.right = [s0, s2]) :
    (d.state = C ∧ d.head = s1 ∧ d.right = [s2] ∧ p = q - 1) ∨
    (d.state = B ∧ d.head = s2 ∧ d.right = [s2, s0, s2] ∧ p = q + 1) := by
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
end WilyCoyote.Solved
