import WilyCoyote.Targets
import WilyCoyote.Proofs.LeftRegionAlternates
namespace WilyCoyote.Solved
open Sym St

private theorem left_len_step (c c' : Config) (p p' : Int)
    (h : stepP (c, p) = some (c', p')) (hp : 1 ≤ p) (hp' : 1 ≤ p')
    (hlen : c.left.length = (p - 1).toNat) :
    c'.left.length = (p' - 1).toNat := by
  rcases c with ⟨s, l, x, r⟩
  rcases c' with ⟨s', l', x', r'⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move] at h ⊢
  all_goals
    rcases h with ⟨h1, hp'eq⟩
    rcases h1 with ⟨hs, hl, hx, hr⟩
    subst s'
    subst l'
    subst x'
    subst r'
    subst p'
    simp at hlen ⊢
    omega

theorem left_len_run : ∀ k q x r c p,
    runP k (⟨q, [], x, r⟩, 1) = some (c, p) →
    (∀ j ≤ k, ∀ d e, runP j (⟨q, [], x, r⟩, 1) = some (d, e) → 1 ≤ e) →
    c.left.length = (p - 1).toNat := by
  intro k
  induction k with
  | zero =>
      intro q x r c p h hsafe
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      simp
  | succ k ih =>
      intro q x r c p h hsafe
      have hp1 : 1 ≤ p := hsafe (k+1) (by omega) c p h
      have hall := h
      rw [runP_succ_last] at h
      cases hk : runP k (⟨q, [], x, r⟩, 1) with
      | none => simp [hk] at h
      | some b =>
          rcases b with ⟨c0, p0⟩
          simp only [hk, Option.bind_some] at h
          have hsafe0 : ∀ j ≤ k, ∀ d e, runP j (⟨q, [], x, r⟩, 1) = some (d, e) → 1 ≤ e := by
            intro j hj d e hd
            exact hsafe j (by omega) d e hd
          have hp0 : 1 ≤ p0 := hsafe0 k (by omega) c0 p0 hk
          have hlen0 := ih q x r c0 p0 hk hsafe0
          exact left_len_step c0 c p0 p h hp0 hp1 hlen0

private theorem stepP_frame (c c' : Config) (p p' : Int) (l : List Sym)
    (h : stepP (c, p) = some (c', p')) (hne : c.left ≠ []) :
    stepP (⟨c.state, c.left ++ l, c.head, c.right⟩, p) =
      some (⟨c'.state, c'.left ++ l, c'.head, c'.right⟩, p') := by
  rcases c with ⟨s, l0, x, r⟩
  rcases c' with ⟨s', l1, x', r'⟩
  cases s <;> cases x <;> cases l0 <;> cases r <;>
    simp [stepP, coyote, move] at h ⊢
  all_goals
    simp at hne
  all_goals
    rcases h with ⟨h1, hp'eq⟩
    rcases h1 with ⟨hs, hl, hx, hr⟩
    subst s'
    subst l1
    subst x'
    subst r'
    subst p'
    simp <;> omega

private theorem stepP_frame_empty (c c' : Config) (p' : Int) (l : List Sym)
    (hp1 : 1 ≤ p') (h : stepP (c, 1) = some (c', p')) (hnil : c.left = []) :
    stepP (⟨c.state, l, c.head, c.right⟩, 1) =
      some (⟨c'.state, c'.left ++ l, c'.head, c'.right⟩, p') := by
  rcases c with ⟨s, ll, x, r⟩
  rcases c' with ⟨s', ll', x', r'⟩
  simp at hnil
  subst ll
  cases s <;> cases x <;> cases r <;>
    simp [stepP, coyote, move] at h ⊢
  all_goals
    rcases h with ⟨h1, hp'eq⟩
    rcases h1 with ⟨hs, hl, hx, hr⟩
    subst s'
    subst ll'
    subst x'
    subst r'
    subst p'
    simp <;> omega

private theorem runP_frame_aux :
  ∀ (k : Nat) (q : St) (x : Sym) (r l : List Sym) (c : Config) (p : Int),
    runP k (⟨q, [], x, r⟩, 1) = some (c, p) →
    (∀ j ≤ k, ∀ d e, runP j (⟨q, [], x, r⟩, 1) = some (d, e) → 1 ≤ e) →
    runP k (⟨q, l, x, r⟩, 1) = some (⟨c.state, c.left ++ l, c.head, c.right⟩, p) ∧
    (∀ j ≤ k, ∀ d e, runP j (⟨q, l, x, r⟩, 1) = some (d, e) →
      ∃ d0 e0, runP j (⟨q, [], x, r⟩, 1) = some (d0, e0) ∧ e = e0 ∧
        d = ⟨d0.state, d0.left ++ l, d0.head, d0.right⟩) := by
  intro k
  induction k with
  | zero =>
      intro q x r l c p h hsafe
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      constructor
      · rfl
      · intro j hj d e hd
        have hj0 : j = 0 := by omega
        subst j
        change some (⟨q, l, x, r⟩, (1 : Int)) = some (d, e) at hd
        cases hd
        exact ⟨⟨q, [], x, r⟩, 1, rfl, rfl, rfl⟩
  | succ k ih =>
      intro q x r l c p h hsafe
      have hp1 : 1 ≤ p := hsafe (k+1) (by omega) c p h
      have hall := h
      rw [runP_succ_last] at h
      cases hk : runP k (⟨q, [], x, r⟩, 1) with
      | none => simp [hk] at h
      | some b =>
          rcases b with ⟨c0, p0⟩
          simp only [hk, Option.bind_some] at h
          have hsafe0 : ∀ j ≤ k, ∀ d e, runP j (⟨q, [], x, r⟩, 1) = some (d, e) → 1 ≤ e := by
            intro j hj d e hd
            exact hsafe j (by omega) d e hd
          have ih0 := ih q x r l c0 p0 hk hsafe0
          rcases ih0 with ⟨hpfx, hpfxall⟩
          have hp0 : 1 ≤ p0 := hsafe0 k (by omega) c0 p0 hk
          have hlen0 := left_len_run k q x r c0 p0 hk hsafe0
          have hstep : stepP (⟨c0.state, c0.left ++ l, c0.head, c0.right⟩, p0) =
              some (⟨c.state, c.left ++ l, c.head, c.right⟩, p) := by
            by_cases hnil : c0.left = []
            · have hp0eq : p0 = 1 := by
                rw [hnil] at hlen0
                simp at hlen0
                omega
              subst p0
              simpa [hnil] using stepP_frame_empty c0 c p l hp1 h hnil
            · exact stepP_frame c0 c p0 p l h hnil
          rw [runP_succ_last, hpfx]
          simp only [Option.bind_some]
          rw [hstep]
          constructor
          · rfl
          · intro j hj d e hd
            by_cases hjk : j ≤ k
            · have hres := hpfxall j hjk d e hd
              rcases hres with ⟨d0, e0, hd0, he, hddef⟩
              exact ⟨d0, e0, hd0, he, by rw [hddef]⟩
            · have hj_eq : j = k + 1 := by omega
              subst j
              have hd' : runP (k + 1) (⟨q, l, x, r⟩, 1) =
                  some (⟨c.state, c.left ++ l, c.head, c.right⟩, p) := by
                rw [runP_succ_last, hpfx]
                simp only [Option.bind_some]
                rw [hstep]
              rw [hd'] at hd
              cases hd
              exact ⟨c, p, hall, rfl, rfl⟩

theorem RunFrame : Targets.RunFrame := by
  intro k q x r l c p h hsafe
  exact (runP_frame_aux k q x r l c p h hsafe).1
end WilyCoyote.Solved
