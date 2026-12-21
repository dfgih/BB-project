import WilyCoyote.Targets
import WilyCoyote.Lemmas

/-! More backward predecessor classifications for the WC-106 chain. -/

namespace WilyCoyote.Solved
open Sym St

theorem a_s0_empty_pred2 (d c : Config) (p q : Int)
    (h : stepP (d, q) = some (c, p))
    (hA : c.state = A) (h0 : c.head = s0) (hr : c.right = []) :
    ((d.state = B ∧ d.head = s1) ∨ (d.state = C ∧ d.head = s2)) ∧
    (d.right = [] ∨ d.right = [s0]) ∧ p = q + 1 := by
  rcases d with ⟨s, l, x, r⟩
  rcases c with ⟨cs, cl, cx, cr⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move] at h hA h0 hr ⊢
  all_goals
    rcases h with ⟨hcfg, hp⟩
    rcases hcfg with ⟨hcs, hcl, hcx, hcr⟩
    subst cs
    subst cl
    subst cx
    subst cr
    simp_all

theorem a_s0_s1s0s2_pred (d c : Config) (p q : Int)
    (h : stepP (d, q) = some (c, p))
    (hA : c.state = A) (h0 : c.head = s0) (hr : c.right = [s1, s0, s2]) :
    ((d.state = B ∧ d.head = s1 ∧ d.right = [s0, s1, s0, s2] ∧ p = q + 1) ∨
     (d.state = C ∧ d.head = s2 ∧ d.right = [s0, s1, s0, s2] ∧ p = q + 1) ∨
     (d.state = A ∧ d.head = s2 ∧ d.right = [s0, s2] ∧ p = q - 1)) := by
  rcases d with ⟨s, l, x, r⟩
  rcases c with ⟨cs, cl, cx, cr⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move] at h hA h0 hr ⊢
  all_goals
    rcases h with ⟨hcfg, hp⟩
    rcases hcfg with ⟨hcs, hcl, hcx, hcr⟩
    subst cs
    subst cl
    subst cx
    subst cr
    simp_all

theorem b_s2_s2s0s2_pred (d c : Config) (p q : Int)
    (h : stepP (d, q) = some (c, p))
    (hB : c.state = B) (h2 : c.head = s2) (hr : c.right = [s2, s0, s2]) :
    d.state = A ∧ d.head = s0 ∧ d.right = [s2, s2, s0, s2] ∧ p = q + 1 := by
  rcases d with ⟨s, l, x, r⟩
  rcases c with ⟨cs, cl, cx, cr⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move] at h hB h2 hr ⊢
  all_goals
    rcases h with ⟨hcfg, hp⟩
    rcases hcfg with ⟨hcs, hcl, hcx, hcr⟩
    subst cs
    subst cl
    subst cx
    subst cr
    simp_all
end WilyCoyote.Solved
