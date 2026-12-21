import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.LeftRegionAlternates

/-! Generic lifting of a position-and-left-length-guarded step-local predicate to runP. -/

namespace WilyCoyote.Solved
open Sym St

theorem backward_step {s0 : Config × Int} {P : Config → Prop}
    (hclosed : ∀ d c p q, 1 ≤ p → 1 ≤ q →
      (d.left.length : Int) + 1 = q → (c.left.length : Int) + 1 = p →
      stepP (d, q) = some (c, p) → P c → P d)
    (k : Nat) (c : Config) (p : Int) (hk : 1 ≤ k)
    (h : runP k s0 = some (c, p)) (hc : P c) (hp : 1 ≤ p)
    (hlen_c : (c.left.length : Int) + 1 = p)
    (hprev_ok : ∀ d q, runP (k - 1) s0 = some (d, q) →
      1 ≤ q ∧ (d.left.length : Int) + 1 = q) :
    ∃ d q, runP (k - 1) s0 = some (d, q) ∧ P d := by
  rw [← Nat.sub_add_cancel hk] at h
  rw [runP_succ_last] at h
  cases hprev : runP (k - 1) s0 with
  | none => simp [hprev] at h
  | some b =>
      rcases b with ⟨d, q⟩
      simp only [hprev, Option.bind_some] at h
      have hq := (hprev_ok d q hprev).1
      have hlen_d := (hprev_ok d q hprev).2
      refine ⟨d, q, rfl, ?_⟩
      exact hclosed d c p q hp hq hlen_d hlen_c h hc
end WilyCoyote.Solved
