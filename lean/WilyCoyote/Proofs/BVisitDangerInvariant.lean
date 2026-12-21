import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.LeftRegionAlternates
import WilyCoyote.Proofs.RunFrame
import WilyCoyote.Proofs.BackwardStep

/-! Reducing BVisitDanger to a position-and-left-length-guarded backward-closed invariant. -/

namespace WilyCoyote.Solved
open Sym St

theorem bvisit_danger_of_invariant (P : Config → Prop)
    (hclosed : ∀ d c p q, 1 ≤ p → 1 ≤ q →
      (d.left.length : Int) + 1 = q → (c.left.length : Int) + 1 = p →
      stepP (d, q) = some (c, p) → P c → P d)
    (htarget : ∀ (c : Config) (p : Int), c.state = B → c.head = s2 → c.right = [] → P c)
    (hstart : ∀ x r, (∀ y ∈ x :: r, y ≠ s0) →
      P ⟨B, [], x, r⟩ → Dangerous (x :: r)) :
    Targets.BVisitDanger := by
  intro x r hz k c p h hsafe hB hr h2
  have go : ∀ m d e,
      (∀ j ≤ m, ∀ f g, runP j (⟨B, [], x, r⟩, 1) = some (f, g) → 1 ≤ g) →
      runP m (⟨B, [], x, r⟩, 1) = some (d, e) → P d →
      P ⟨B, [], x, r⟩ := by
    intro m
    induction m with
    | zero =>
        intro d e _ hd hp
        simp [runP] at hd
        rcases hd with ⟨rfl, rfl⟩
        exact hp
    | succ m ih =>
        intro d e hs hd hp
        have he : 1 ≤ e := hs (m + 1) (by omega) d e hd
        have hlen_e : (d.left.length : Int) + 1 = e := by
          have hnat := left_len_run (m + 1) B x r d e hd (by
            intro j hj f g hfg
            exact hs j hj f g hfg)
          omega
        rcases backward_step hclosed (m + 1) d e (by omega) hd hp he hlen_e (by
          intro d0 q hd0
          have hq : 1 ≤ q := hs m (by omega) d0 q hd0
          have hnat := left_len_run m B x r d0 q hd0 (by
            intro j hj f g hfg
            exact hs j (by omega) f g hfg)
          constructor
          · exact hq
          · omega) with ⟨d0, q, hd0, hpd0⟩
        exact ih d0 q (by
          intro j hj f g hfg
          exact hs j (by omega) f g hfg) hd0 hpd0
  exact hstart x r hz (go k c p hsafe h (htarget c p hB h2 hr))
end WilyCoyote.Solved
