import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.LeftRegionAlternates
import WilyCoyote.Proofs.RightZeroLocations
/-!
# WC-110 `NeverBTwoFromVisits`

Bridge: `RunFrame`, `BVisitDanger`, `EntryWordsZeroFree`, `EntryShape` and
`OrbitAvoidsDanger` together give `NeverBTwoAtRightEnd`.

Sketch. Suppose the machine is in state B on a 2 at the right end at time `m`. Steps 0 to 10
are checked by computation. Later, the head sits right of cell 0, so look at the last time
`t` it stood on cell 0; the step after it is an entry to cell 1, and from then on the run
never goes back to cell 0.

* `EntryShape` says the entry is in B or is the harmless C-visit. The C-visit is three steps,
  states C, A, A, then back on cell 0, so it cannot contain the bad B.
* In B, `EntryWordsZeroFree` makes the entry word zero-free. `RunFrame` (used backwards, see
  `nbt_frame`) turns the run into the run on the word alone, so `BVisitDanger` says the word is
  dangerous, which `OrbitAvoidsDanger` forbids.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/
namespace WilyCoyote.Solved
open Sym St

/-! ### Small facts about `runP` -/

theorem nbt_runP_add (n m : Nat) (x : Config × Int) :
    runP (n + m) x = (runP n x).bind (runP m) := by
  induction n generalizing x with
  | zero => simp [runP]
  | succ n ih =>
    rw [Nat.add_right_comm]
    simp only [runP]
    cases h : stepP x with
    | none => simp
    | some y => simp [ih]

theorem nbt_stepP_pos (c c' : Config) (p p' : Int) (h : stepP (c, p) = some (c', p')) :
    p' = p + 1 ∨ p' = p - 1 := by
  rcases c with ⟨q, l, x, r⟩
  cases q <;> cases x <;> simp [stepP, coyote, move] at h <;>
    first
    | (rcases h with ⟨_, h2⟩; omega)
    | (cases l <;> cases r <;> simp at h <;> omega)


theorem nbt_stepP_of_step (c d : Config) (p : Int) (h : step coyote c = some d) :
    ∃ p', stepP (c, p) = some (d, p') := by
  rcases c with ⟨q, l, x, r⟩
  cases q <;> cases x <;> simp [step, stepP, move, coyote] at h ⊢ <;> assumption

theorem nbt_runP_of_run : ∀ n (c d : Config) (p : Int),
    run coyote n c = some d → ∃ p', runP n (c, p) = some (d, p') := by
  intro n
  induction n with
  | zero => intro c d p h; simp only [run, Option.some.injEq] at h; subst d; exact ⟨p, rfl⟩
  | succ n ih =>
    intro c d p h
    change (step coyote c).bind (run coyote n) = some d at h
    cases hs : step coyote c with
    | none => simp [hs] at h
    | some e =>
      simp only [hs, Option.bind_some] at h
      obtain ⟨p1, hp1⟩ := nbt_stepP_of_step c e p hs
      obtain ⟨pd, hpd⟩ := ih e d p1 h
      exact ⟨pd, by simp [runP, hp1, hpd]⟩

/-! ### The right end is at least cell 1 from step 1 on -/

theorem nbt_hi_step (c c' : Config) (p q : Int)
    (h : stepP (c, p) = some (c', q)) : c.hiCell p ≤ c'.hiCell q := by
  rcases c with ⟨s, l, x, r⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move, Config.hiCell] at h ⊢
  all_goals
    rcases h with ⟨rfl, rfl⟩
    simp <;> omega

theorem nbt_hi_at_one : ∀ k c p, At (k + 1) c p → 1 ≤ c.hiCell p := by
  intro k
  induction k with
  | zero =>
      intro c p h
      unfold At at h
      simp [runP] at h
      rcases h with ⟨rfl, rfl⟩
      simp [init, move, Config.hiCell]
  | succ j ih =>
      intro c p h
      unfold At at h
      rw [runP_succ_last] at h
      cases hk : runP (j + 1) (init, 0) with
      | none => simp [hk] at h
      | some b =>
          simp only [hk, Option.bind_some] at h
          rcases b with ⟨c', p'⟩
          have hb := ih c' p' hk
          have hs := nbt_hi_step c' c p' p h
          omega

/-! ### The last time on cell 0 -/

theorem nbt_at_unique {n : Nat} {c c' : Config} {p p' : Int} (h : At n c p) (h' : At n c' p') :
    c = c' ∧ p = p' := by
  unfold At at h h'
  rw [h] at h'
  simpa using h'

theorem nbt_at_succ {n : Nat} {c : Config} {p : Int} (h : At (n + 1) c p) :
    ∃ c0 p0, At n c0 p0 ∧ stepP (c0, p0) = some (c, p) := by
  unfold At at h
  rw [runP_succ_last] at h
  cases hk : runP n (init, 0) with
  | none => simp [hk] at h
  | some b =>
    rcases b with ⟨c0, p0⟩
    simp only [hk, Option.bind_some] at h
    exact ⟨c0, p0, hk, h⟩

theorem nbt_last_zero : ∀ m c p, At m c p → 1 ≤ p →
    ∃ t d, t < m ∧ At t d 0 ∧ ∀ j, t < j → j ≤ m → ∀ e f, At j e f → 1 ≤ f := by
  intro m
  induction m with
  | zero =>
    intro c p h hp
    unfold At at h
    simp [runP] at h
    obtain ⟨_, h2⟩ := h
    omega
  | succ m ih =>
    intro c p h hp
    obtain ⟨c0, p0, h0, hs⟩ := nbt_at_succ h
    have hpos := nbt_stepP_pos c0 c p0 p hs
    by_cases hz : p0 = 0
    · subst hz
      refine ⟨m, c0, by omega, h0, ?_⟩
      intro j hj1 hj2 e f hef
      have hj : j = m + 1 := by omega
      subst hj
      have hu := nbt_at_unique hef h
      omega
    · have hp0 : 1 ≤ p0 := by omega
      obtain ⟨t, d, htm, htd, hsafe⟩ := ih c0 p0 h0 hp0
      refine ⟨t, d, by omega, htd, ?_⟩
      intro j hj1 hj2 e f hef
      by_cases hjm : j ≤ m
      · exact hsafe j hj1 hjm e f hef
      · have hj : j = m + 1 := by omega
        subst hj
        have hu := nbt_at_unique hef h
        omega

/-! ### `RunFrame` used backwards -/

theorem nbt_stepP_same (c c' : Config) (p : Int) (c1 : Config) (p1 : Int)
    (hs : c.state = c'.state) (hh : c.head = c'.head)
    (h : stepP (c, p) = some (c1, p1)) : ∃ c2, stepP (c', p) = some (c2, p1) := by
  unfold stepP at h ⊢
  simp only [] at h ⊢
  rw [← hs, ← hh]
  cases hr : coyote c.state c.head with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, Option.map_some] at h ⊢
    refine ⟨move c' r.write r.dir r.next, ?_⟩
    have h2 := congrArg Prod.snd (Option.some.inj h)
    simp only at h2
    rw [← h2]

theorem nbt_frame (hF : Targets.RunFrame) :
    ∀ (k : Nat) (q : St) (x : Sym) (r l : List Sym) (c : Config) (p : Int),
      runP k (⟨q, l, x, r⟩, 1) = some (c, p) →
      (∀ j ≤ k, ∀ d e, runP j (⟨q, l, x, r⟩, 1) = some (d, e) → 1 ≤ e) →
      ∃ c', runP k (⟨q, [], x, r⟩, 1) = some (c', p) ∧
        c = ⟨c'.state, c'.left ++ l, c'.head, c'.right⟩ ∧
        (∀ j ≤ k, ∀ d e, runP j (⟨q, [], x, r⟩, 1) = some (d, e) → 1 ≤ e) := by
  intro k
  induction k with
  | zero =>
    intro q x r l c p h hs
    simp [runP] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨q, [], x, r⟩, rfl, by simp, ?_⟩
    intro j hj d e hd
    have hj0 : j = 0 := by omega
    subst hj0
    simp [runP] at hd
    omega
  | succ k ih =>
    intro q x r l c p h hs
    have hall := h
    rw [runP_succ_last] at h
    cases hk : runP k (⟨q, l, x, r⟩, 1) with
    | none => simp [hk] at h
    | some b =>
      rcases b with ⟨c0, p0⟩
      simp only [hk, Option.bind_some] at h
      have hs0 : ∀ j ≤ k, ∀ d e, runP j (⟨q, l, x, r⟩, 1) = some (d, e) → 1 ≤ e :=
        fun j hj d e hd => hs j (by omega) d e hd
      obtain ⟨c', hc'run, hc0, hsafe'⟩ := ih q x r l c0 p0 hk hs0
      have hp1 : 1 ≤ p := hs (k + 1) (Nat.le_refl _) c p hall
      subst hc0
      obtain ⟨c'', hstep⟩ := nbt_stepP_same ⟨c'.state, c'.left ++ l, c'.head, c'.right⟩ c' p0 c p rfl rfl h
      have hrun'' : runP (k + 1) (⟨q, [], x, r⟩, 1) = some (c'', p) := by
        rw [runP_succ_last, hc'run]
        simpa using hstep
      have hsafe'' : ∀ j ≤ k + 1, ∀ d e, runP j (⟨q, [], x, r⟩, 1) = some (d, e) → 1 ≤ e := by
        intro j hj d e hd
        by_cases hjk : j ≤ k
        · exact hsafe' j hjk d e hd
        · have hj : j = k + 1 := by omega
          subst hj
          rw [hrun''] at hd
          simp at hd
          omega
      have hfr := hF (k + 1) q x r l c'' p hrun'' hsafe''
      rw [hall] at hfr
      simp only [Option.some.injEq, Prod.mk.injEq] at hfr
      exact ⟨c'', hrun'', hfr.1, hsafe''⟩


/-! ### The C-visit and the first ten steps -/

theorem nbt_cvisit (l r' : List Sym) (b : Sym) (hb : b ≠ s0) :
    (∃ c1, runP 1 (⟨C, l, s2, b :: r'⟩, 1) = some (c1, 2) ∧ c1.state = A) ∧
    (∃ c2, runP 2 (⟨C, l, s2, b :: r'⟩, 1) = some (c2, 1) ∧ c2.state = A) ∧
    (∃ c3, runP 3 (⟨C, l, s2, b :: r'⟩, 1) = some (c3, 0)) := by
  cases b
  · exact absurd rfl hb
  · exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩⟩
  · exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩⟩

theorem nbt_at_ten : ∃ c, At 10 c 0 := ⟨_, rfl⟩

theorem nbt_early (m : Nat) (hm : m ≤ 9) (c : Config) (h : run coyote m init = some c)
    (hB : c.state = B) (hR : c.right = []) : c.head ≠ s2 := by
  have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [run, step, coyote, move, init] at h <;> subst h <;> simp at hB hR ⊢

/-! ### The theorem -/

theorem NeverBTwoFromVisits : Targets.NeverBTwoFromVisits := by
  intro hFrame hDanger hZF hShape hOrbit c ⟨m, hm⟩ hB hR hh
  by_cases hm9 : m ≤ 9
  · exact nbt_early m hm9 c hm hB hR hh
  have hm10 : 10 ≤ m := by omega
  obtain ⟨p, hp⟩ := nbt_runP_of_run m init c 0 hm
  have hAt : At m c p := hp
  obtain ⟨k0, rfl⟩ : ∃ k0, m = k0 + 1 := ⟨m - 1, by omega⟩
  have hhi := nbt_hi_at_one k0 c p hAt
  have hp1 : 1 ≤ p := by simpa [Config.hiCell, hR] using hhi
  obtain ⟨t, d, htm, hAtd, hsafe⟩ := nbt_last_zero (k0 + 1) c p hAt hp1
  -- the time-10 visit to cell 0 forces `t ≥ 10`
  have ht10 : 10 ≤ t := by
    by_cases hlt : 10 ≤ t
    · exact hlt
    · obtain ⟨c10, h10⟩ := nbt_at_ten
      have := hsafe 10 (by omega) (by omega) c10 0 h10
      omega
  -- split the run at time `t + 1`
  obtain ⟨k, hk⟩ : ∃ k, k0 + 1 = (t + 1) + k := ⟨k0 - t, by omega⟩
  have hsplit : runP ((t + 1) + k) (init, 0) = some (c, p) := by rw [← hk]; exact hAt
  rw [nbt_runP_add] at hsplit
  cases hr1 : runP (t + 1) (init, 0) with
  | none => simp [hr1] at hsplit
  | some b1 =>
    rcases b1 with ⟨c1, p1⟩
    simp only [hr1, Option.bind_some] at hsplit
    have hAt1 : At (t + 1) c1 p1 := hr1
    have hp1' : 1 ≤ p1 := hsafe (t + 1) (by omega) (by omega) c1 p1 hAt1
    obtain ⟨c0, p0, h0, hs0⟩ := nbt_at_succ hAt1
    have hu := nbt_at_unique h0 hAtd
    obtain ⟨rfl, rfl⟩ := hu
    have hpos := nbt_stepP_pos c0 c1 0 p1 hs0
    have hp1eq : p1 = 1 := by omega
    subst hp1eq
    have hsub : ∀ j ≤ k, ∀ d' e, runP j (c1, 1) = some (d', e) → 1 ≤ e := by
      intro j hj d' e hd'
      have hat : At ((t + 1) + j) d' e := by
        unfold At
        rw [nbt_runP_add, hr1]
        simpa using hd'
      exact hsafe ((t + 1) + j) (by omega) (by omega) d' e hat
    rcases hShape t c1 c0 h0 hAt1 (by omega) with hB1 | ⟨hC1, hhead, hne, hrs⟩
    · -- entry in B: the frame argument
      rcases c1 with ⟨q, l, x, r⟩
      simp only at hB1
      subst hB1
      have hz : ∀ y ∈ x :: r, y ≠ s0 :=
        hZF t ⟨B, l, x, r⟩ c0 h0 hAt1 rfl (by omega)
      obtain ⟨c', hc'run, hceq, hsafe'⟩ := nbt_frame hFrame k B x r l c p hsplit hsub
      subst hceq
      simp only at hB hR hh
      have hdang := hDanger x r hz k c' p hc'run hsafe' hB
        (by simpa using hR) hh
      exact hOrbit t ⟨B, l, x, r⟩ c0 h0 hAt1 rfl hdang
    · -- entry in C: three steps C, A, A, then back on cell 0
      rcases c1 with ⟨q, l, x, r⟩
      simp only at hC1 hhead hne hrs
      subst hC1
      subst hhead
      cases r with
      | nil => exact absurd rfl hne
      | cons b r' =>
        have hb : b ≠ s0 := by simpa [Config.rightSym] using hrs
        obtain ⟨⟨c11, h11, hs11⟩, ⟨c12, h12, hs12⟩, ⟨c13, h13⟩⟩ := nbt_cvisit l r' b hb
        by_cases hk3 : 3 ≤ k
        · have := hsub 3 hk3 c13 0 h13
          omega
        · have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hk' with rfl | rfl | rfl
          · simp [runP] at hsplit
            obtain ⟨rfl, _⟩ := hsplit
            simp at hB
          · rw [h11] at hsplit
            simp at hsplit
            obtain ⟨rfl, _⟩ := hsplit
            simp [hs11] at hB
          · rw [h12] at hsplit
            simp at hsplit
            obtain ⟨rfl, _⟩ := hsplit
            simp [hs12] at hB

end WilyCoyote.Solved
