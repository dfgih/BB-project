import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.RunFrame

/-! Inverse of `RunFrame`: a safe run started with extra left tape can be
    projected to the isolated run.  This is the transfer needed to feed a real
    B-visit into `BVisitDanger`. -/

namespace WilyCoyote.Solved
open Sym St

private theorem stepP_frame_back (c0 : Config) (l : List Sym) (p q : Int) (d : Config)
    (_hp : 1 ≤ p) (hq : 1 ≤ q) (hlen : c0.left.length = (p - 1).toNat)
    (hstep : stepP (⟨c0.state, c0.left ++ l, c0.head, c0.right⟩, p) = some (d, q)) :
    ∃ d0, stepP (c0, p) = some (d0, q) ∧
      d = ⟨d0.state, d0.left ++ l, d0.head, d0.right⟩ := by
  rcases c0 with ⟨s, cl, x, r⟩
  cases s <;> cases x <;> cases cl <;> cases l <;> cases r <;>
    simp [stepP, coyote, move] at hstep ⊢
  all_goals
    simp at hlen
    try omega
    try
      rcases hstep with ⟨hcfg, hpq⟩
      subst d
      refine ⟨_, ⟨rfl, hpq⟩, rfl⟩
    try
      cases hstep
      refine ⟨_, rfl, rfl⟩

theorem runP_frame_back : ∀ (k : Nat) (q : St) (x : Sym) (r l : List Sym)
    (c : Config) (p : Int),
    runP k (⟨q, l, x, r⟩, 1) = some (c, p) →
    (∀ j ≤ k, ∀ d e, runP j (⟨q, l, x, r⟩, 1) = some (d, e) → 1 ≤ e) →
    ∃ c0, runP k (⟨q, [], x, r⟩, 1) = some (c0, p) ∧
      c = ⟨c0.state, c0.left ++ l, c0.head, c0.right⟩ ∧
      (∀ j ≤ k, ∀ d0 e, runP j (⟨q, [], x, r⟩, 1) = some (d0, e) → 1 ≤ e) := by
  intro k
  induction k with
  | zero =>
      intro q x r l c p h hsafe
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨⟨q, [], x, r⟩, rfl, rfl, ?_⟩
      intro j hj d0 e hd
      have hj0 : j = 0 := by omega
      subst j
      simp [runP] at hd
      rcases hd with ⟨rfl, rfl⟩
      simp
  | succ k ih =>
      intro q x r l c p h hsafe
      rw [runP_succ_last] at h
      cases hmid : runP k (⟨q, l, x, r⟩, 1) with
      | none => simp [hmid] at h
      | some b =>
          rcases b with ⟨cm, pm⟩
          simp only [hmid, Option.bind_some] at h
          cases hstep : stepP (cm, pm) with
          | none => simp [hstep] at h
          | some b =>
              rcases b with ⟨cf, pf⟩
              rw [hstep] at h
              injection h with hp
              cases hp
              have hsafe_pre : ∀ j ≤ k, ∀ d e, runP j (⟨q, l, x, r⟩, 1) = some (d, e) → 1 ≤ e := by
                intro j hj d e hd
                exact hsafe j (by omega) d e hd
              rcases ih q x r l cm pm hmid hsafe_pre with ⟨c0, hrun0, hrel, hsafe0⟩
              have hlen0 : c0.left.length = (pm - 1).toNat :=
                left_len_run k q x r c0 pm hrun0 hsafe0
              have hp : 1 ≤ pm := hsafe k (by omega) cm pm hmid
              have hq : 1 ≤ p := hsafe (k + 1) (by omega) c p
                (by simp [runP_succ_last, hmid, hstep])
              rw [hrel] at hstep
              rcases stepP_frame_back c0 l pm p c hp hq hlen0 hstep with
                ⟨d0, hstep0, hcf⟩
              have hrun0' : runP (k + 1) (⟨q, [], x, r⟩, 1) = some (d0, p) := by
                rw [runP_succ_last, hrun0]
                simp [hstep0]
              refine ⟨d0, hrun0', hcf, ?_⟩
              intro j hj d e hd
              by_cases hjle : j ≤ k
              · exact hsafe0 j hjle d e hd
              · have hjEq : j = k + 1 := by omega
                subst j
                rw [hrun0'] at hd
                injection hd with heq
                cases heq
                exact hq

/-! A real B-visit with extra left tape inherits `BVisitDanger` from the
    isolated visit produced above. -/

theorem b_visit_danger_with_left (hBVD : Targets.BVisitDanger) :
    ∀ (k : Nat) (x : Sym) (r l : List Sym) (c : Config) (p : Int),
      (∀ y ∈ x :: r, y ≠ s0) →
      runP k (⟨B, l, x, r⟩, 1) = some (c, p) →
      (∀ j ≤ k, ∀ d e, runP j (⟨B, l, x, r⟩, 1) = some (d, e) → 1 ≤ e) →
      c.state = B → c.right = [] → c.head = s2 → Dangerous (x :: r) := by
  intro k x r l c p hz hrun hsafe hc hright hhead
  rcases runP_frame_back k B x r l c p hrun hsafe with ⟨c0, hrun0, hrel, hsafe0⟩
  rw [hrel] at hc hright hhead
  exact hBVD x r hz k c0 p hrun0 hsafe0 hc hright hhead
private theorem stepP_frame_back_at (c0 : Config) (l : List Sym) (p q : Int) (d : Config) (p0 : Int)
    (_hp0 : p0 ≤ p) (hq0 : p0 ≤ q) (hlen : c0.left.length = (p - p0).toNat)
    (hstep : stepP (⟨c0.state, c0.left ++ l, c0.head, c0.right⟩, p) = some (d, q)) :
    ∃ d0, stepP (c0, p) = some (d0, q) ∧
      d = ⟨d0.state, d0.left ++ l, d0.head, d0.right⟩ := by
  rcases c0 with ⟨s, cl, x, r⟩
  cases s <;> cases x <;> cases cl <;> cases l <;> cases r <;>
    simp [stepP, coyote, move] at hstep ⊢
  all_goals
    simp at hlen
    try omega
    try
      rcases hstep with ⟨hcfg, hpq⟩
      subst d
      refine ⟨_, ⟨rfl, hpq⟩, rfl⟩
    try
      cases hstep
      refine ⟨_, rfl, rfl⟩

private theorem left_len_step_at (c c' : Config) (p p' p0 : Int)
    (h : stepP (c, p) = some (c', p')) (hp0 : p0 ≤ p) (hp0' : p0 ≤ p')
    (hlen : c.left.length = (p - p0).toNat) :
    c'.left.length = (p' - p0).toNat := by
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

theorem left_len_run_at : ∀ k q x r p0 c p,
    runP k (⟨q, [], x, r⟩, p0) = some (c, p) →
    (∀ j ≤ k, ∀ d e, runP j (⟨q, [], x, r⟩, p0) = some (d, e) → p0 ≤ e) →
    c.left.length = (p - p0).toNat := by
  intro k
  induction k with
  | zero =>
      intro q x r p0 c p h hsafe
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      simp
  | succ k ih =>
      intro q x r p0 c p h hsafe
      have hp0p : p0 ≤ p := hsafe (k+1) (by omega) c p h
      have hall := h
      rw [runP_succ_last] at h
      cases hk : runP k (⟨q, [], x, r⟩, p0) with
      | none => simp [hk] at h
      | some b =>
          rcases b with ⟨c0, p0'⟩
          simp only [hk, Option.bind_some] at h
          have hsafe0 : ∀ j ≤ k, ∀ d e, runP j (⟨q, [], x, r⟩, p0) = some (d, e) → p0 ≤ e := by
            intro j hj d e hd
            exact hsafe j (by omega) d e hd
          have hp00 : p0 ≤ p0' := hsafe0 k (by omega) c0 p0' hk
          have hlen0 := ih q x r p0 c0 p0' hk hsafe0
          exact left_len_step_at c0 c p0' p p0 h hp00 hp0p hlen0

theorem runP_frame_back_at : ∀ (k : Nat) (q : St) (l : List Sym) (x : Sym) (r : List Sym) (p0 : Int)
    (c : Config) (p : Int),
    runP k (⟨q, l, x, r⟩, p0) = some (c, p) →
    (∀ j ≤ k, ∀ d e, runP j (⟨q, l, x, r⟩, p0) = some (d, e) → p0 ≤ e) →
    ∃ c0, runP k (⟨q, [], x, r⟩, p0) = some (c0, p) ∧
      c = ⟨c0.state, c0.left ++ l, c0.head, c0.right⟩ ∧
      (∀ j ≤ k, ∀ d0 e, runP j (⟨q, [], x, r⟩, p0) = some (d0, e) → p0 ≤ e) := by
  intro k
  induction k with
  | zero =>
      intro q l x r p0 c p h hsafe
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨⟨q, [], x, r⟩, rfl, rfl, ?_⟩
      intro j hj d0 e hd
      have hj0 : j = 0 := by omega
      subst j
      simp [runP] at hd
      rcases hd with ⟨rfl, rfl⟩
      simp
  | succ k ih =>
      intro q l x r p0 c p h hsafe
      rw [runP_succ_last] at h
      cases hmid : runP k (⟨q, l, x, r⟩, p0) with
      | none => simp [hmid] at h
      | some b =>
          rcases b with ⟨cm, pm⟩
          simp only [hmid, Option.bind_some] at h
          cases hstep : stepP (cm, pm) with
          | none => simp [hstep] at h
          | some b =>
              rcases b with ⟨cf, pf⟩
              rw [hstep] at h
              injection h with hp
              cases hp
              have hsafe_pre : ∀ j ≤ k, ∀ d e, runP j (⟨q, l, x, r⟩, p0) = some (d, e) → p0 ≤ e := by
                intro j hj d e hd
                exact hsafe j (by omega) d e hd
              rcases ih q l x r p0 cm pm hmid hsafe_pre with ⟨c0, hrun0, hrel, hsafe0⟩
              have hlen0 : c0.left.length = (pm - p0).toNat :=
                left_len_run_at k q x r p0 c0 pm hrun0 hsafe0
              have hp0m : p0 ≤ pm := hsafe k (by omega) cm pm hmid
              have hq0 : p0 ≤ p := hsafe (k + 1) (by omega) c p (by simp [runP_succ_last, hmid, hstep])
              rw [hrel] at hstep
              rcases stepP_frame_back_at c0 l pm p c p0 hp0m hq0 hlen0 hstep with ⟨d0, hstep0, hcf⟩
              have hrun0' : runP (k + 1) (⟨q, [], x, r⟩, p0) = some (d0, p) := by
                rw [runP_succ_last, hrun0]
                simp [hstep0]
              refine ⟨d0, hrun0', hcf, ?_⟩
              intro j hj d e hd
              by_cases hjle : j ≤ k
              · exact hsafe0 j hjle d e hd
              · have hjEq : j = k + 1 := by omega
                subst j
                rw [hrun0'] at hd
                injection hd with heq
                cases heq
                exact hq0

end WilyCoyote.Solved
