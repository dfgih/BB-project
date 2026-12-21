import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.LeftRegionAlternates
namespace WilyCoyote.Solved
open Sym St

theorem stepP_fst (c c' : Config) (p p' : Int)
    (h : stepP (c, p) = some (c', p')) : step coyote c = some c' := by
  rcases c with ⟨s, l, x, r⟩
  rcases c' with ⟨s', l', x', r'⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, step, coyote, move] at h ⊢
  all_goals
    rcases h with ⟨h1, hp⟩
    rcases h1 with ⟨hs, hl, hx, hr⟩
    subst s'
    subst l'
    subst x'
    subst r'
    simp

theorem stepP_none (c : Config) (p : Int)
    (h : stepP (c, p) = none) : step coyote c = none := by
  rcases c with ⟨s, l, x, r⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, step, coyote, move] at h ⊢

theorem reachable_at : ∀ n c, run coyote n init = some c → ∃ p, At n c p := by
  intro n
  induction n with
  | zero =>
      intro c h
      simp [run] at h
      rcases h with rfl
      exact ⟨0, rfl⟩
  | succ n ih =>
      intro c h
      rw [run_succ_last] at h
      cases hprev : run coyote n init with
      | none => simp [hprev] at h
      | some d =>
          rcases ih d hprev with ⟨p, hp⟩
          simp only [hprev, Option.bind_some] at h
          unfold At at hp ⊢
          rw [runP_succ_last, hp]
          simp only [Option.bind_some]
          -- stepP's position component is p + direction
          cases hstep : stepP (d, p) with
          | none =>
              have hnone : step coyote d = none := stepP_none d p hstep
              rw [hnone] at h
              contradiction
          | some b =>
              rcases b with ⟨e, q⟩
              have heq : e = c := by
                have hc : step coyote d = some c := h
                have he : step coyote d = some e := stepP_fst d e p q hstep
                rw [hc] at he
                injection he with hEq
                exact hEq.symm
              exact ⟨q, by simpa [hstep, heq]⟩

theorem at_predecessor : ∀ (n : Nat) (c : Config) (p : Int),
    At (n + 1) c p → ∃ d q, At n d q ∧ stepP (d, q) = some (c, p) := by
  intro n c p h
  unfold At at h
  rw [runP_succ_last] at h
  cases hprev : runP n (init, 0) with
  | none => simp [hprev] at h
  | some b =>
      rcases b with ⟨d, q⟩
      simp only [hprev, Option.bind_some] at h
      cases hstep : stepP (d, q) with
      | none => simp [hstep] at h
      | some b =>
          rcases b with ⟨e, r⟩
          rw [hstep] at h
          injection h with hpair
          cases hpair
          exact ⟨d, q, hprev, hstep⟩

theorem at_step_forward : ∀ (n : Nat) (c : Config) (p : Int) (c' : Config) (p' : Int),
    At n c p → stepP (c, p) = some (c', p') → At (n + 1) c' p' := by
  intro n c p c' p' h hstep
  unfold At at h ⊢
  rw [runP_succ_last, h]
  simp [hstep]

theorem runP_three_cVisit (x : Sym) (l r : List Sym) (b : Sym) (hb : b ≠ s0) (p : Int) :
    runP 3 (⟨C, x :: l, s2, b :: r⟩, p) =
      some (⟨A, l, x, s1 :: (if b = s1 then s2 else s1) :: r⟩, p - 1) := by
  cases b
  · exact False.elim (hb rfl)
  · simp [runP, stepP, step, coyote, move]
  · simp [runP, stepP, step, coyote, move]

theorem step_to_B_at_one (d c : Config) (p : Int)
    (h : stepP (d, p) = some (c, 1)) (hc : c.state = B) :
    d.state = A ∧ d.head = s0 ∧ c.head = d.rightSym ∧ c.right = d.right.tail := by
  rcases d with ⟨ds, dl, dx, dr⟩
  cases ds <;> cases dx <;> cases dl <;> cases dr <;>
    simp [stepP, step, coyote, move] at h ⊢
  all_goals
    rcases h with ⟨hcfg, hpos⟩
    cases hcfg
    simp at hc ⊢
    try rfl

theorem step_to_C_at_one (d c : Config) (p : Int)
    (h : stepP (d, p) = some (c, 1)) (hc : c.state = C) (hp : p = 0) :
    d.state = B ∧ d.head = s2 ∧ c.head = d.rightSym ∧ c.right = d.right.tail := by
  rcases d with ⟨ds, dl, dx, dr⟩
  cases ds <;> cases dx <;> cases dl <;> cases dr <;>
    simp [stepP, step, coyote, move] at h ⊢
  all_goals
    rcases h with ⟨hcfg, hpos⟩
    cases hcfg
    simp at hc ⊢
    try { omega }
    try rfl

theorem b_entry_pred (n : Nat) (d c : Config)
    (hd : At n d 0) (hc : At (n + 1) c 1) (hB : c.state = B) :
    d.state = A ∧ d.head = s0 ∧ c.head = d.rightSym ∧ c.right = d.right.tail := by
  rcases at_predecessor n c 1 hc with ⟨d', q, hd', hstep⟩
  unfold At at hd hd'
  rw [hd] at hd'
  injection hd' with hp
  cases hp
  exact step_to_B_at_one d c 0 hstep hB

theorem c_entry_pred (n : Nat) (d c : Config)
    (hd : At n d 0) (hc : At (n + 1) c 1) (hC : c.state = C) :
    d.state = B ∧ d.head = s2 ∧ c.head = d.rightSym ∧ c.right = d.right.tail := by
  rcases at_predecessor n c 1 hc with ⟨d', q, hd', hstep⟩
  unfold At at hd hd'
  rw [hd] at hd'
  injection hd' with hp
  cases hp
  exact step_to_C_at_one d c 0 hstep hC rfl

theorem stepP_pos (d c : Config) (p p' : Int)
    (h : stepP (d, p) = some (c, p')) : p' = p + 1 ∨ p' = p - 1 := by
  rcases d with ⟨ds, dl, dx, dr⟩
  cases ds <;> cases dx <;> cases dl <;> cases dr <;>
    simp [stepP, coyote, move] at h ⊢
  all_goals omega

theorem at_predecessor_pos : ∀ (n : Nat) (c : Config) (p : Int),
    At (n + 1) c p → ∃ d q, At n d q ∧ (p = q + 1 ∨ p = q - 1) := by
  intro n c p h
  rcases at_predecessor n c p h with ⟨d, q, hd, hstep⟩
  rcases stepP_pos d c q p hstep with hp | hp
  · exact ⟨d, q, hd, Or.inl hp⟩
  · exact ⟨d, q, hd, Or.inr hp⟩

theorem exists_zero_to_one : ∀ (n : Nat) (c : Config) (p : Int),
    At n c p → 1 ≤ p → ∃ m d e, m < n ∧ At m d 0 ∧ At (m + 1) e 1 := by
  intro n
  induction n with
  | zero =>
      intro c p h hp
      unfold At at h
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      omega
  | succ n ih =>
      intro c p h hp
      rcases at_predecessor n c p h with ⟨d, q, hd, hstep⟩
      rcases stepP_pos d c q p hstep with hpos | hpos
      · by_cases hq : q = 0
        · subst q
          exact ⟨n, d, c, by omega, hd, by simpa [hpos] using h⟩
        · have hq1 : 1 ≤ q := by omega
          rcases ih d q hd hq1 with ⟨m, e, f, hm, he, hef⟩
          exact ⟨m, e, f, by omega, he, hef⟩
      · have hq1 : 1 ≤ q := by omega
        rcases ih d q hd hq1 with ⟨m, e, f, hm, he, hef⟩
        exact ⟨m, e, f, by omega, he, hef⟩

theorem exists_max_crossing : ∀ N,
    (∃ m d e, m < N ∧ At m d 0 ∧ At (m + 1) e 1) →
    ∃ m d e, m < N ∧ At m d 0 ∧ At (m + 1) e 1 ∧
      ∀ m' d' e', m' < N → At m' d' 0 → At (m' + 1) e' 1 → m' ≤ m := by
  intro N
  induction N with
  | zero =>
      intro h
      rcases h with ⟨m, d, e, hm, hd, he⟩
      omega
  | succ N ih =>
      intro h
      by_cases hlast : ∃ d e, At N d 0 ∧ At (N + 1) e 1
      · rcases hlast with ⟨d, e, hd, he⟩
        refine ⟨N, d, e, by omega, hd, he, ?_⟩
        intro m' d' e' hm' hd' he'
        omega
      · have hsmall : ∃ m d e, m < N ∧ At m d 0 ∧ At (m + 1) e 1 := by
          rcases h with ⟨m, d, e, hm, hd, he⟩
          refine ⟨m, d, e, ?_, hd, he⟩
          by_cases hmN : m < N
          · exact hmN
          · exfalso
            have hmEq : m = N := by omega
            subst m
            exact hlast ⟨d, e, hd, he⟩
        rcases ih hsmall with ⟨m, d, e, hm, hd, he, hmax⟩
        refine ⟨m, d, e, by omega, hd, he, ?_⟩
        intro m' d' e' hm' hd' he'
        have hm'N : m' < N := by
          by_cases hm'N : m' < N
          · exact hm'N
          · exfalso
            have hm'eq : m' = N := by omega
            subst m'
            exact hlast ⟨d', e', hd', he'⟩
        exact hmax m' d' e' hm'N hd' he'

theorem exists_last_zero_to_one : ∀ (n : Nat) (c : Config) (p : Int),
    At n c p → 1 ≤ p → ∃ m d e, m < n ∧ At m d 0 ∧ At (m + 1) e 1 ∧
      ∀ m' d' e', m' < n → At m' d' 0 → At (m' + 1) e' 1 → m' ≤ m := by
  intro n c p h hp
  exact exists_max_crossing n (exists_zero_to_one n c p h hp)

theorem exists_one_to_zero : ∀ (k : Nat) (a : Nat) (c d : Config) (q : Int),
    At a c 1 → At (a + k) d q → q ≤ 0 →
    ∃ t e f, a ≤ t ∧ t < a + k ∧ At t e 1 ∧ At (t + 1) f 0 := by
  intro k
  induction k with
  | zero =>
      intro a c d q hstart htarget hq
      unfold At at hstart htarget
      simp at htarget
      rw [hstart] at htarget
      injection htarget with hp
      cases hp
      omega
  | succ k ih =>
      intro a c d q hstart htarget hq
      have htarget' : At (a + k + 1) d q := by simpa [Nat.add_assoc] using htarget
      rcases at_predecessor (a + k) d q htarget' with ⟨d', q', hd', hstep⟩
      rcases stepP_pos d' d q' q hstep with hpos | hpos
      · have hq' : q' ≤ 0 := by omega
        rcases ih a c d' q' hstart hd' hq' with ⟨t, e, f, hta, htk, he, hef⟩
        exact ⟨t, e, f, hta, by omega, he, hef⟩
      · by_cases hq'le : q' ≤ 0
        · rcases ih a c d' q' hstart hd' hq'le with ⟨t, e, f, hta, htk, he, hef⟩
          exact ⟨t, e, f, hta, by omega, he, hef⟩
        · have hq'1 : q' = 1 := by omega
          have hq0 : q = 0 := by omega
          subst q'
          subst q
          exact ⟨a + k, d', d, by omega, by omega, hd', at_step_forward (a + k) d' 1 d 0 hd' hstep⟩

theorem exists_zero_to_one_between : ∀ (k : Nat) (a : Nat) (c d : Config) (q : Int),
    At a c 0 → At (a + k) d q → 1 ≤ q →
    ∃ t e f, a ≤ t ∧ t < a + k ∧ At t e 0 ∧ At (t + 1) f 1 := by
  intro k
  induction k with
  | zero =>
      intro a c d q hstart htarget hq
      unfold At at hstart htarget
      simp at htarget
      rw [hstart] at htarget
      injection htarget with hp
      cases hp
      omega
  | succ k ih =>
      intro a c d q hstart htarget hq
      have htarget' : At (a + k + 1) d q := by simpa [Nat.add_assoc] using htarget
      rcases at_predecessor (a + k) d q htarget' with ⟨d', q', hd', hstep⟩
      rcases stepP_pos d' d q' q hstep with hpos | hpos
      · by_cases hq'ge : 1 ≤ q'
        · rcases ih a c d' q' hstart hd' hq'ge with ⟨t, e, f, hta, htk, he, hef⟩
          exact ⟨t, e, f, hta, by omega, he, hef⟩
        · have hq'0 : q' = 0 := by omega
          have hq1 : q = 1 := by omega
          subst q'
          subst q
          exact ⟨a + k, d', d, by omega, by omega, hd', at_step_forward (a + k) d' 0 d 1 hd' hstep⟩
      · have hq' : 1 ≤ q' := by omega
        rcases ih a c d' q' hstart hd' hq' with ⟨t, e, f, hta, htk, he, hef⟩
        exact ⟨t, e, f, hta, by omega, he, hef⟩

theorem post_last_pos : ∀ (n : Nat) (c : Config) (p : Int),
    At n c p → 1 ≤ p →
    ∀ m d e, m < n → At m d 0 → At (m + 1) e 1 →
      (∀ m' d' e', m' < n → At m' d' 0 → At (m' + 1) e' 1 → m' ≤ m) →
      ∀ j f q, m + 1 ≤ j → j < n → At j f q → 1 ≤ q := by
  intro n c p hc hp m d e hm hd he hmax j f q hjlo hjhi hf
  by_cases hq : 1 ≤ q
  · exact hq
  · exfalso
    have hqle : q ≤ 0 := by omega
    have hadd1 : (m + 1) + (j - (m + 1)) = j := Nat.add_sub_of_le hjlo
    have hstart : At (m + 1) e 1 := he
    have htarget : At ((m + 1) + (j - (m + 1))) f q := by simpa [hadd1] using hf
    rcases exists_one_to_zero (j - (m + 1)) (m + 1) e f q hstart htarget hqle with
      ⟨t, g, h, htg, htj, htg1, hth0⟩
    have ht1n : t + 1 ≤ n := by omega
    have hn_eq : (t + 1) + (n - (t + 1)) = n := Nat.add_sub_of_le ht1n
    have htarget2 : At ((t + 1) + (n - (t + 1))) c p := by simpa [hn_eq] using hc
    rcases exists_zero_to_one_between (n - (t + 1)) (t + 1) h c p hth0 htarget2 hp with
      ⟨t', g', h', ht't, ht'n, ht'0, ht'1⟩
    have ht'n' : t' < n := by omega
    have hgt : m < t' := by omega
    have hle := hmax t' g' h' ht'n' ht'0 ht'1
    omega

theorem runP_of_at_add : ∀ (a k : Nat) (e c : Config) (q p : Int),
    At a e q → At (a + k) c p → runP k (e, q) = some (c, p) := by
  intro a k
  induction k with
  | zero =>
      intro e c q p he hc
      unfold At at he hc
      simp at hc
      rw [he] at hc
      injection hc with h
      cases h
      rfl
  | succ k ih =>
      intro e c q p he hc
      have hc' : At (a + k + 1) c p := by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc
      rcases at_predecessor (a + k) c p hc' with ⟨d, r, hd, hstep⟩
      have hrun : runP k (e, q) = some (d, r) := ih e d q r he hd
      rw [runP_succ_last, hrun]
      simp [hstep]

theorem at_unique : ∀ n c p c' p', At n c p → At n c' p' → c = c' ∧ p = p' := by
  intro n c p c' p' h h'
  unfold At at h h'
  rw [h] at h'
  injection h' with hp
  cases hp
  exact ⟨rfl, rfl⟩

theorem at_add : ∀ (a k : Nat) (c d : Config) (q p : Int),
    At a c q → runP k (c, q) = some (d, p) → At (a + k) d p := by
  intro a k
  induction k with
  | zero =>
      intro c d q p hc hrun
      simp [runP] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      simpa using hc
  | succ k ih =>
      intro c d q p hc hrun
      rw [runP_succ_last] at hrun
      cases hmid : runP k (c, q) with
      | none => simp [hmid] at hrun
      | some b =>
          rcases b with ⟨e, r⟩
          simp only [hmid, Option.bind_some] at hrun
          cases hstep : stepP (e, r) with
          | none => simp [hstep] at hrun
          | some b =>
              rcases b with ⟨d', p'⟩
              rw [hstep] at hrun
              injection hrun with hp
              cases hp
              exact at_step_forward (a + k) e r d p (ih c e q r hc hmid) hstep

theorem runP_split : ∀ (a k : Nat) (s0 : Config × Int) (c : Config) (p : Int),
    runP (a + k) s0 = some (c, p) →
    ∃ e q, runP a s0 = some (e, q) ∧ runP k (e, q) = some (c, p) := by
  intro a k
  induction k with
  | zero =>
      intro s0 c p h
      refine ⟨c, p, ?_, rfl⟩
      simpa using h
  | succ k ih =>
      intro s0 c p h
      have h' : runP (a + k + 1) s0 = some (c, p) := by simpa [Nat.add_assoc] using h
      rw [runP_succ_last] at h'
      cases hmid : runP (a + k) s0 with
      | none => simp [hmid] at h'
      | some b =>
          rcases b with ⟨f, r⟩
          simp only [hmid, Option.bind_some] at h'
          cases hstep : stepP (f, r) with
          | none => simp [hstep] at h'
          | some b =>
              rcases b with ⟨c', p'⟩
              rw [hstep] at h'
              injection h' with hp
              cases hp
              rcases ih s0 f r hmid with ⟨e, q, hrun, hrest⟩
              refine ⟨e, q, hrun, ?_⟩
              rw [runP_succ_last, hrest]
              simpa [hstep]

theorem not_dangerous_s1 : ¬ Dangerous [s1] := by
  unfold Dangerous dangerRun
  simp [dangerStep]

theorem dangerous_s2 : Dangerous [s2] := by
  unfold Dangerous dangerRun
  simp [dangerStep]

theorem not_dangerous_s2s1 : ¬ Dangerous [s2, s1] := by
  unfold Dangerous dangerRun
  simp [dangerStep]

theorem run_of_runP : ∀ (n : Nat) (c : Config) (p : Int),
    runP n (init, 0) = some (c, p) → run coyote n init = some c := by
  intro n
  induction n with
  | zero =>
      intro c p h
      simp [runP, run] at h ⊢
      exact h.1
  | succ n ih =>
      intro c p h
      rw [runP_succ_last] at h
      cases hmid : runP n (init, 0) with
      | none => simp [hmid] at h
      | some b =>
          rcases b with ⟨d, q⟩
          simp only [hmid, Option.bind_some] at h
          cases hstep : stepP (d, q) with
          | none => simp [hstep] at h
          | some b =>
              rcases b with ⟨c', p'⟩
              rw [hstep] at h
              injection h with hp
              cases hp
              rw [run_succ_last]
              rw [ih d q hmid]
              simpa using stepP_fst d c q p hstep

theorem reachable_of_at : ∀ (n : Nat) (c : Config) (p : Int), At n c p → Reachable c := by
  intro n c p h
  unfold At at h
  exact ⟨n, run_of_runP n c p h⟩

theorem c_entry_head_of_entry_shape (hES : _root_.WilyCoyote.Targets.EntryShape) :
    ∀ n c d, At n d 0 → At (n + 1) c 1 → 6 ≤ n + 1 →
      c.state = C → c.head = s2 ∧ c.right ≠ [] ∧ c.rightSym ≠ s0 := by
  intro n c d hd hc hn hC
  rcases hES n c d hd hc hn with hB | hC'
  · rw [hC] at hB
    cases hB
  · exact hC'.2

theorem entry_shape_apply (hES : _root_.WilyCoyote.Targets.EntryShape) :
    ∀ n c d, At n d 0 → At (n + 1) c 1 → 6 ≤ n + 1 →
      c.state = B ∨ (c.state = C ∧ c.head = s2 ∧ c.right ≠ [] ∧ c.rightSym ≠ s0) := by
  intro n c d
  exact hES n c d

theorem step_to_C_left (d e : Config)
    (h : stepP (d, 0) = some (e, 1)) (hd : d.state = B) (hx : d.head = s2) :
    e.left = s2 :: d.left := by
  rcases d with ⟨ds, dl, dx, dr⟩
  cases ds <;> cases dx <;> cases dl <;> cases dr <;>
    simp [stepP, coyote, move] at h ⊢
  all_goals
    simp at hd hx
    try
      cases h
      rfl
    try
      rcases h with ⟨hcfg, hp⟩
      rw [← hcfg]
      rfl

theorem c_visit_three_from_entry : ∀ (n : Nat) (d e : Config) (b : Sym) (r : List Sym),
    At n d 0 → At (n + 1) e 1 → e.state = C → e.head = s2 → e.right = b :: r → b ≠ s0 →
    ∃ f q, runP 3 (e, 1) = some (f, q) ∧ f.state = A := by
  intro n d e b r hd he hC hhead hright hb
  rcases at_predecessor n e 1 he with ⟨d', q, hd', hstep⟩
  unfold At at hd hd'
  rw [hd] at hd'
  injection hd' with hp
  cases hp
  have hpred := step_to_C_at_one d e 0 hstep hC rfl
  have hleft : e.left = s2 :: d.left := step_to_C_left d e hstep hpred.1 hpred.2.1
  have heq : e = ⟨C, s2 :: d.left, s2, b :: r⟩ := by
    rcases e with ⟨es, el, ex, er⟩
    simp at hC hhead hright hleft
    subst es
    subst el
    subst ex
    subst er
    rfl
  subst e
  refine ⟨⟨A, d.left, s2, s1 :: (if b = s1 then s2 else s1) :: r⟩, 0, ?_, rfl⟩
  simpa using runP_three_cVisit s2 d.left r b hb 1

theorem not_dangerous_s1s2s2 : ¬ Dangerous [s1, s2, s2] := by
  unfold Dangerous dangerRun
  simp [dangerStep]

theorem rightSym_cons (s : St) (l : List Sym) (x b : Sym) (t : List Sym) :
    (⟨s, l, x, b :: t⟩ : Config).rightSym = b := by
  rfl

theorem b_entry_word_eq_pred_right : ∀ (n : Nat) (d e : Config),
    At n d 0 → At (n + 1) e 1 → e.state = B → d.right ≠ [] →
    e.head :: e.right = d.right := by
  intro n d e hd he hB hnil
  rcases b_entry_pred n d e hd he hB with ⟨hds, hdx, hhead, hright⟩
  rcases d with ⟨ds, dl, dx, dr⟩
  cases dr with
  | nil => contradiction
  | cons b t =>
      have hb : (⟨ds, dl, dx, b :: t⟩ : Config).rightSym = b := rightSym_cons ds dl dx b t
      rw [hb] at hhead
      rcases e with ⟨es, el, ex, er⟩
      simp at hhead hright ⊢
      subst ex
      subst er
      simp

theorem b_entry_pred_right_zero_free (hEWZF : _root_.WilyCoyote.Targets.EntryWordsZeroFree) :
    ∀ n d e, At n d 0 → At (n + 1) e 1 → e.state = B → 2 ≤ n + 1 →
      ∀ y ∈ d.right, y ≠ s0 := by
  intro n d e hd he hB hn y hy
  by_cases hnil : d.right = []
  · simp [hnil] at hy
  · have hz := hEWZF n e d hd he hB hn
    have hw := b_entry_word_eq_pred_right n d e hd he hB hnil
    have hy' : y ∈ e.head :: e.right := by simpa [hw] using hy
    exact hz y hy'

theorem leftSym_cons (s : St) (b : Sym) (t : List Sym) (x : Sym) (r : List Sym) :
    (⟨s, b :: t, x, r⟩ : Config).leftSym = b := by
  rfl

theorem leftSym_nil (s : St) (x : Sym) (r : List Sym) :
    (⟨s, [], x, r⟩ : Config).leftSym = s0 := by
  rfl

theorem c_entry_left_take2 (n : Nat) (d e : Config)
    (hd : At n d 0) (he : At (n + 1) e 1) (hC : e.state = C) :
    e.left.take 2 = [s2, s1] := by
  rcases at_predecessor n e 1 he with ⟨d', q, hd', hstep⟩
  unfold At at hd hd'
  rw [hd] at hd'
  injection hd' with hp
  cases hp
  have hpred := step_to_C_at_one d e 0 hstep hC rfl
  have hleft : e.left = s2 :: d.left := step_to_C_left d e hstep hpred.1 hpred.2.1
  have hreach : Reachable d := reachable_of_at n d 0 hd
  have hone := bLeftIsOne d hreach hpred.1
  rw [hleft]
  rcases d with ⟨ds, dl, dx, dr⟩
  cases dl with
  | nil =>
      rw [leftSym_nil] at hone
      cases hone
  | cons b t =>
      have hb' := leftSym_cons ds b t dx dr
      rw [hb'] at hone
      subst b
      simp

theorem rightSym_nil (s : St) (l : List Sym) (x : Sym) :
    (⟨s, l, x, []⟩ : Config).rightSym = s0 := by
  rfl

theorem b_entry_right_nil_head : ∀ (n : Nat) (d e : Config),
    At n d 0 → At (n + 1) e 1 → e.state = B → d.right = [] → e.head = s0 := by
  intro n d e hd he hB hnil
  rcases b_entry_pred n d e hd he hB with ⟨hds, hdx, hhead, hright⟩
  rcases d with ⟨ds, dl, dx, dr⟩
  simp at hnil
  subst dr
  rw [rightSym_nil ds dl dx] at hhead
  exact hhead

theorem b_entry_head_ne_s0_right_ne_nil : ∀ (n : Nat) (d e : Config),
    At n d 0 → At (n + 1) e 1 → e.state = B → e.head ≠ s0 → d.right ≠ [] := by
  intro n d e hd he hB hne hnil
  exact hne (b_entry_right_nil_head n d e hd he hB hnil)

theorem b_entry_word_shape : ∀ (n : Nat) (d e : Config),
    At n d 0 → At (n + 1) e 1 → e.state = B →
    (d.right = [] ∧ e.head :: e.right = [s0]) ∨
      (d.right ≠ [] ∧ e.head :: e.right = d.right) := by
  intro n d e hd he hB
  by_cases hnil : d.right = []
  · left
    refine ⟨hnil, ?_⟩
    have hh := b_entry_right_nil_head n d e hd he hB hnil
    have hr := (b_entry_pred n d e hd he hB).2.2.2
    rw [hh, hr, hnil]
    simp
  · right
    exact ⟨hnil, b_entry_word_eq_pred_right n d e hd he hB hnil⟩

theorem c_entry_word_shape : ∀ (n : Nat) (d c : Config),
    At n d 0 → At (n + 1) c 1 → c.state = C →
    (d.right = [] ∧ c.head :: c.right = [s0]) ∨
      (d.right ≠ [] ∧ c.head :: c.right = d.right) := by
  intro n d c hd hc hC
  rcases c_entry_pred n d c hd hc hC with ⟨hds, hdx, hhead, hright⟩
  by_cases hnil : d.right = []
  · left
    refine ⟨hnil, ?_⟩
    rcases d with ⟨ds, dl, dx, dr⟩
    simp at hnil
    subst dr
    rw [rightSym_nil ds dl dx] at hhead
    rw [hhead, hright]
    simp
  · right
    refine ⟨hnil, ?_⟩
    rcases d with ⟨ds, dl, dx, dr⟩
    cases dr with
    | nil => contradiction
    | cons b t =>
        rw [rightSym_cons ds dl dx b t] at hhead
        rw [hhead, hright]
        simp

theorem at_zero_init : At 0 init 0 := by
  simp [At, runP]

theorem at_one_init : At 1 ⟨B, [s1], s0, []⟩ 1 := by
  simp [At, runP, stepP, coyote, move, init]

theorem at_two_init : At 2 ⟨A, [], s1, [s2]⟩ 0 := by
  have h1 := at_one_init
  have hs : stepP (⟨B, [s1], s0, []⟩, 1) = some (⟨A, [], s1, [s2]⟩, 0) := by
    simp [stepP, coyote, move]
  simpa using at_step_forward 1 ⟨B, [s1], s0, []⟩ 1 ⟨A, [], s1, [s2]⟩ 0 h1 hs

theorem at_three_init : At 3 ⟨A, [], s0, [s2, s2]⟩ (-1) := by
  have h2 := at_two_init
  have hs : stepP (⟨A, [], s1, [s2]⟩, 0) = some (⟨A, [], s0, [s2, s2]⟩, -1) := by
    simp [stepP, coyote, move]
  simpa using at_step_forward 2 ⟨A, [], s1, [s2]⟩ 0 ⟨A, [], s0, [s2, s2]⟩ (-1) h2 hs

theorem at_four_init : At 4 ⟨B, [s1], s2, [s2]⟩ 0 := by
  have h3 := at_three_init
  have hs : stepP (⟨A, [], s0, [s2, s2]⟩, -1) = some (⟨B, [s1], s2, [s2]⟩, 0) := by
    simp [stepP, coyote, move]
  simpa using at_step_forward 3 ⟨A, [], s0, [s2, s2]⟩ (-1) ⟨B, [s1], s2, [s2]⟩ 0 h3 hs

theorem at_five_init : At 5 ⟨C, [s2, s1], s2, []⟩ 1 := by
  have h4 := at_four_init
  have hs : stepP (⟨B, [s1], s2, [s2]⟩, 0) = some (⟨C, [s2, s1], s2, []⟩, 1) := by
    simp [stepP, coyote, move]
  simpa using at_step_forward 4 ⟨B, [s1], s2, [s2]⟩ 0 ⟨C, [s2, s1], s2, []⟩ 1 h4 hs

theorem at_six_init : At 6 ⟨A, [s2, s2, s1], s0, []⟩ 2 := by
  have h5 := at_five_init
  have hs : stepP (⟨C, [s2, s1], s2, []⟩, 1) = some (⟨A, [s2, s2, s1], s0, []⟩, 2) := by
    simp [stepP, coyote, move]
  simpa using at_step_forward 5 ⟨C, [s2, s1], s2, []⟩ 1 ⟨A, [s2, s2, s1], s0, []⟩ 2 h5 hs

theorem at_seven_init : At 7 ⟨B, [s1, s2, s2, s1], s0, []⟩ 3 := by
  have h6 := at_six_init
  have hs : stepP (⟨A, [s2, s2, s1], s0, []⟩, 2) = some (⟨B, [s1, s2, s2, s1], s0, []⟩, 3) := by
    simp [stepP, coyote, move]
  simpa using at_step_forward 6 ⟨A, [s2, s2, s1], s0, []⟩ 2 ⟨B, [s1, s2, s2, s1], s0, []⟩ 3 h6 hs

theorem at_eight_init : At 8 ⟨A, [s2, s2, s1], s1, [s2]⟩ 2 := by
  have h7 := at_seven_init
  have hs : stepP (⟨B, [s1, s2, s2, s1], s0, []⟩, 3) = some (⟨A, [s2, s2, s1], s1, [s2]⟩, 2) := by
    simp [stepP, coyote, move]
  simpa using at_step_forward 7 ⟨B, [s1, s2, s2, s1], s0, []⟩ 3 ⟨A, [s2, s2, s1], s1, [s2]⟩ 2 h7 hs

theorem at_nine_init : At 9 ⟨A, [s2, s1], s2, [s2, s2]⟩ 1 := by
  have h8 := at_eight_init
  have hs : stepP (⟨A, [s2, s2, s1], s1, [s2]⟩, 2) = some (⟨A, [s2, s1], s2, [s2, s2]⟩, 1) := by
    simp [stepP, coyote, move]
  simpa using at_step_forward 8 ⟨A, [s2, s2, s1], s1, [s2]⟩ 2 ⟨A, [s2, s1], s2, [s2, s2]⟩ 1 h8 hs

theorem at_ten_init : At 10 ⟨A, [s1], s2, [s1, s2, s2]⟩ 0 := by
  have h9 := at_nine_init
  have hs : stepP (⟨A, [s2, s1], s2, [s2, s2]⟩, 1) = some (⟨A, [s1], s2, [s1, s2, s2]⟩, 0) := by
    simp [stepP, coyote, move]
  simpa using at_step_forward 9 ⟨A, [s2, s1], s2, [s2, s2]⟩ 1 ⟨A, [s1], s2, [s1, s2, s2]⟩ 0 h9 hs

theorem at_eleven_init : At 11 ⟨A, [], s1, [s1, s1, s2, s2]⟩ (-1) := by
  have h10 := at_ten_init
  have hs : stepP (⟨A, [s1], s2, [s1, s2, s2]⟩, 0) = some (⟨A, [], s1, [s1, s1, s2, s2]⟩, -1) := by
    simp [stepP, coyote, move]
  simpa using at_step_forward 10 ⟨A, [s1], s2, [s1, s2, s2]⟩ 0 ⟨A, [], s1, [s1, s1, s2, s2]⟩ (-1) h10 hs

theorem at_twelve_init : At 12 ⟨A, [], s0, [s2, s1, s1, s2, s2]⟩ (-2) := by
  have h11 := at_eleven_init
  have hs : stepP (⟨A, [], s1, [s1, s1, s2, s2]⟩, -1) = some (⟨A, [], s0, [s2, s1, s1, s2, s2]⟩, -2) := by
    simp [stepP, coyote, move]
  simpa using at_step_forward 11 ⟨A, [], s1, [s1, s1, s2, s2]⟩ (-1) ⟨A, [], s0, [s2, s1, s1, s2, s2]⟩ (-2) h11 hs

theorem at_thirteen_init : At 13 ⟨B, [s1], s2, [s1, s1, s2, s2]⟩ (-1) := by
  have h12 := at_twelve_init
  have hs : stepP (⟨A, [], s0, [s2, s1, s1, s2, s2]⟩, -2) = some (⟨B, [s1], s2, [s1, s1, s2, s2]⟩, -1) := by
    simp [stepP, coyote, move]
  simpa using at_step_forward 12 ⟨A, [], s0, [s2, s1, s1, s2, s2]⟩ (-2) ⟨B, [s1], s2, [s1, s1, s2, s2]⟩ (-1) h12 hs

/-! WC-110: the harmless C-visit does not produce a B at cell 1. -/

theorem c_visit_no_B_at_one : ∀ (n : Nat) (d e : Config) (b : Sym) (r : List Sym),
    At n d 0 → At (n + 1) e 1 → e.state = C → e.head = s2 → e.right = b :: r → b ≠ s0 →
    ∀ j f, j ≤ 3 → At (n + 1 + j) f 1 → f.state ≠ B := by
  intro n d e b r hd he hC hhead hright hb j f hj hf
  rcases at_predecessor n e 1 he with ⟨d', q, hd', hstep⟩
  unfold At at hd hd'
  rw [hd] at hd'
  injection hd' with hp
  cases hp
  have hpred := step_to_C_at_one d e 0 hstep hC rfl
  have hleft : e.left = s2 :: d.left := step_to_C_left d e hstep hpred.1 hpred.2.1
  have heq : e = ⟨C, s2 :: d.left, s2, b :: r⟩ := by
    rcases e with ⟨es, el, ex, er⟩
    simp at hC hhead hright hleft
    subst es
    subst el
    subst ex
    subst er
    rfl
  subst e
  have hrun : runP j (⟨C, s2 :: d.left, s2, b :: r⟩, 1) = some (f, 1) := by
    exact runP_of_at_add (n + 1) j (⟨C, s2 :: d.left, s2, b :: r⟩) f 1 1 he hf
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj' with rfl | rfl | rfl | rfl
  · simp [runP] at hrun
    subst f
    simp
  · cases b with
    | s0 => contradiction
    | s1 => simp [runP, stepP, coyote, move] at hrun
    | s2 => simp [runP, stepP, coyote, move] at hrun
  · cases b with
    | s0 => contradiction
    | s1 =>
        simp [runP, stepP, coyote, move] at hrun
        subst f
        simp
    | s2 =>
        simp [runP, stepP, coyote, move] at hrun
        subst f
        simp
  · cases b with
    | s0 => contradiction
    | s1 => simp [runP, stepP, coyote, move] at hrun
    | s2 => simp [runP, stepP, coyote, move] at hrun

theorem c_visit_no_B_safe : ∀ (n : Nat) (d e : Config) (b : Sym) (r : List Sym),
    At n d 0 → At (n + 1) e 1 → e.state = C → e.head = s2 → e.right = b :: r → b ≠ s0 →
    ∀ j f q, j ≤ 3 → At (n + 1 + j) f q → 1 ≤ q → f.state ≠ B := by
  intro n d e b r hd he hC hhead hright hb j f q hj hf hqpos
  rcases at_predecessor n e 1 he with ⟨d', q0, hd', hstep⟩
  unfold At at hd hd'
  rw [hd] at hd'
  injection hd' with hp
  cases hp
  have hpred := step_to_C_at_one d e 0 hstep hC rfl
  have hleft : e.left = s2 :: d.left := step_to_C_left d e hstep hpred.1 hpred.2.1
  have heq : e = ⟨C, s2 :: d.left, s2, b :: r⟩ := by
    rcases e with ⟨es, el, ex, er⟩
    simp at hC hhead hright hleft
    subst es
    subst el
    subst ex
    subst er
    rfl
  subst e
  have hrun : runP j (⟨C, s2 :: d.left, s2, b :: r⟩, 1) = some (f, q) := by
    exact runP_of_at_add (n + 1) j (⟨C, s2 :: d.left, s2, b :: r⟩) f 1 q he hf
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj' with rfl | rfl | rfl | rfl
  <;> cases b with
  | s0 => contradiction
  | s1 =>
      simp [runP, stepP, coyote, move] at hrun
      try
        rcases hrun with ⟨hcfg, hqp⟩
        subst f
        subst q
        simp
  | s2 =>
      simp [runP, stepP, coyote, move] at hrun
      try
        rcases hrun with ⟨hcfg, hqp⟩
        subst f
        subst q
        simp

theorem c_visit_three_zero : ∀ (n : Nat) (d e : Config) (b : Sym) (r : List Sym),
    At n d 0 → At (n + 1) e 1 → e.state = C → e.head = s2 → e.right = b :: r → b ≠ s0 →
    ∃ f, runP 3 (e, 1) = some (f, 0) ∧ f.state = A := by
  intro n d e b r hd he hC hhead hright hb
  rcases c_visit_three_from_entry n d e b r hd he hC hhead hright hb with ⟨f, q, hrun, hf⟩
  have hrun' : runP 3 (e, 1) = some (f, 0) := by
    rcases at_predecessor n e 1 he with ⟨d', q0, hd', hstep⟩
    unfold At at hd hd'
    rw [hd] at hd'
    injection hd' with hp
    cases hp
    have hpred := step_to_C_at_one d e 0 hstep hC rfl
    have hleft : e.left = s2 :: d.left := step_to_C_left d e hstep hpred.1 hpred.2.1
    have heq : e = ⟨C, s2 :: d.left, s2, b :: r⟩ := by
      rcases e with ⟨es, el, ex, er⟩
      simp at hC hhead hright hleft
      subst es
      subst el
      subst ex
      subst er
      rfl
    subst e
    rw [hrun]
    have hexp := runP_three_cVisit s2 d.left r b hb 1
    rw [hexp] at hrun
    injection hrun with hq
    cases hq
    rfl
  exact ⟨f, hrun', hf⟩

theorem c_entry_nonzero_right_late : ∀ (n : Nat) (d e : Config),
    At n d 0 → At (n + 1) e 1 → e.state = C → e.right ≠ [] → 6 ≤ n + 1 := by
  intro n d e hd he hC hne
  by_cases h6 : 6 ≤ n + 1
  · exact h6
  · exfalso
    have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · have hu := at_unique 1 e 1 ⟨B, [s1], s0, []⟩ 1 he at_one_init
      rcases hu with ⟨heq, hpq⟩
      cases heq
      simp at hC
    · have hu := at_unique 2 e 1 ⟨A, [], s1, [s2]⟩ 0 he at_two_init
      rcases hu with ⟨heq, hpq⟩
      cases heq
      simp at hC
    · have hu := at_unique 3 e 1 ⟨A, [], s0, [s2, s2]⟩ (-1) he at_three_init
      rcases hu with ⟨heq, hpq⟩
      cases heq
      simp at hC
    · have hu := at_unique 4 e 1 ⟨B, [s1], s2, [s2]⟩ 0 he at_four_init
      rcases hu with ⟨heq, hpq⟩
      cases heq
      simp at hC
    · have hu := at_unique 5 e 1 ⟨C, [s2, s1], s2, []⟩ 1 he at_five_init
      rcases hu with ⟨heq, hpq⟩
      cases heq
      simp at hne

theorem right_len_pos_run : ∀ k q l x r c p,
    runP k (⟨q, l, x, r⟩, 1) = some (c, p) → 1 ≤ p + (c.right.length : Int) := by
  intro k
  induction k with
  | zero =>
      intro q l x r c p h
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      simp
      omega
  | succ k ih =>
      intro q l x r c p h
      rw [runP_succ_last] at h
      cases hmid : runP k (⟨q, l, x, r⟩, 1) with
      | none => simp [hmid] at h
      | some b =>
          rcases b with ⟨d, q0⟩
          simp only [hmid, Option.bind_some] at h
          have hih := ih q l x r d q0 hmid
          rcases d with ⟨s, l, xx, rr⟩
          rcases c with ⟨cs, cl, cx, cr⟩
          cases s <;> cases xx <;> cases l <;> cases rr <;>
            simp [stepP, coyote, move] at h ⊢
          all_goals
            rcases h with ⟨hcfg, hpq⟩
            simp [List.length] at hcfg hih ⊢
            rcases hcfg with ⟨hcs, hcl, hcx, hcr⟩
            subst cs
            subst cl
            subst cx
            subst cr
            try simp [List.length] at *
            omega

theorem right_len_pos_at : ∀ n c p, At n c p → 1 ≤ n → 1 ≤ p + (c.right.length : Int) := by
  intro n c p h hn
  have hc' : At (1 + (n - 1)) c p := by
    rwa [Nat.add_sub_of_le hn]
  have hrun : runP (n - 1) (⟨B, [s1], s0, []⟩, 1) = some (c, p) := by
    exact runP_of_at_add 1 (n - 1) ⟨B, [s1], s0, []⟩ c 1 p at_one_init hc'
  exact right_len_pos_run (n - 1) B [s1] s0 [] c p hrun

theorem target_pos_of_at : ∀ n c p, At n c p → 1 ≤ n → c.right = [] → 1 ≤ p := by
  intro n c p h hn hr
  have hi := right_len_pos_at n c p h hn
  rw [hr] at hi
  simp at hi
  exact hi

theorem runP_add : ∀ (a k : Nat) (s0 : Config × Int) (e : Config) (q : Int) (c : Config) (p : Int),
    runP a s0 = some (e, q) → runP k (e, q) = some (c, p) → runP (a + k) s0 = some (c, p) := by
  intro a k
  induction k with
  | zero =>
      intro s0 e q c p h0 hk
      simp [runP] at hk
      rcases hk with ⟨rfl, rfl⟩
      simpa using h0
  | succ k ih =>
      intro s0 e q c p h0 hk
      rw [runP_succ_last] at hk
      cases hprev : runP k (e, q) with
      | none => simp [hprev] at hk
      | some b =>
          rcases b with ⟨d, r⟩
          simp only [hprev, Option.bind_some] at hk
          have hpre := ih s0 e q d r h0 hprev
          rw [Nat.add_succ]
          rw [runP_succ_last, hpre]
          simp [hk]

theorem last_crossing_safe : ∀ (n : Nat) (c : Config) (p : Int),
    At n c p → 1 ≤ p →
    ∃ m d e, m < n ∧ At m d 0 ∧ At (m + 1) e 1 ∧
      ∀ j f q, m + 1 ≤ j → j < n → At j f q → 1 ≤ q := by
  intro n c p h hp
  rcases exists_last_zero_to_one n c p h hp with ⟨m, d, e, hm, hd, he, hmax⟩
  exact ⟨m, d, e, hm, hd, he, post_last_pos n c p h hp m d e hm hd he hmax⟩
end WilyCoyote.Solved
