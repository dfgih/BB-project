import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.EntrySeventeen
import WilyCoyote.Proofs.EntryWordsZeroFree
import WilyCoyote.Proofs.BVisitDeterministic
import WilyCoyote.Proofs.RunFrame
import WilyCoyote.Proofs.RunFrameBack
/-!
# WC-140 `EntryShapeFromParts`

From `TripRule`, `MachineVisitIsBVisit`, `VisitDangerHalts`, `VisitWordCorrect`, and
`VisitWordShape`, every entry to cell 1 from step 6 onward is either in state `B`, or in
state `C` reading `s2` with a nonempty right tape whose first symbol is nonzero.

Steps `6 ≤ n + 1 < 17` are checked directly by computation; from step 17 onward, the
same B-visit / C-visit cycle induction as `MachineFollowsTickFromParts` classifies every
entry to cell 1.

Starting from the verified step-17 B-entry (`entry_17`, word `[s1, s2, s2]`), each B-entry
on a `Counter` word starting with `s1` either never returns to cell 0 or first returns to
cell 0 with `e.head = s1` (via `runP_frame_back` and `left_len_run`) and `e.right = visitWord w`
(via `MachineVisitIsBVisit`, `EntryWordsZeroFree`, `VisitDangerHalts`, `VisitWordCorrect`,
and `BVisitDeterministic`). `TripRule` then carries the head to a 3-step C-visit on
`s2 :: b :: r` (`VisitWordShape`), which leaves `s2` on cell 0 and `cStep (visitWord w)` to
the right; a second `TripRule` brings the head back to cell 1 in state `B` on the next
`Counter` word. Strong induction over entry times from 17 closes the theorem.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

private theorem runP_add (m n : Nat) (x : Config × Int) :
    runP (m + n) x = (runP m x).bind (runP n) := by
  induction m generalizing x with
  | zero => simp [runP]
  | succ m ih =>
    rw [Nat.add_right_comm, runP, runP]
    cases h : stepP x with
    | none => simp
    | some x' => simp [ih]

private theorem at_det {n : Nat} {c1 c2 : Config} {p1 p2 : Int}
    (h1 : At n c1 p1) (h2 : At n c2 p2) : c1 = c2 ∧ p1 = p2 := by
  unfold At at h1 h2
  rw [h1] at h2
  injection h2 with h
  exact Prod.mk.inj h

private theorem stepP_pos_diff {c c' : Config} {p p' : Int}
    (h : stepP (c, p) = some (c', p')) : p' = p - 1 ∨ p' = p + 1 := by
  unfold stepP at h
  cases hr : coyote c.state c.head with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    cases hd : r.dir <;> rw [hd] at h <;> simp_all

private theorem at_step {n : Nat} {c c' : Config} {p p' : Int}
    (h1 : At n c p) (h2 : At (n + 1) c' p') : stepP (c, p) = some (c', p') := by
  unfold At at h1 h2
  rw [show n + 1 = n + 1 from rfl, runP_add, h1, Option.bind_some] at h2
  unfold runP at h2
  cases hs : stepP (c, p) with
  | none => simp [hs] at h2
  | some x =>
    rw [hs] at h2
    simpa [runP] using h2

private theorem at_runP {n m : Nat} {c c' : Config} {p p' : Int}
    (h1 : At n c p) (h2 : At (n + m) c' p') : runP m (c, p) = some (c', p') := by
  unfold At at h1 h2
  rw [runP_add, h1, Option.bind_some] at h2
  exact h2

private theorem at_of_runP {n m : Nat} {c c' : Config} {p p' : Int}
    (h1 : At n c p) (h2 : runP m (c, p) = some (c', p')) : At (n + m) c' p' := by
  unfold At at h1 ⊢
  rw [runP_add, h1, Option.bind_some, h2]

private theorem at_prev {n : Nat} {c : Config} {p : Int} (h : At (n + 1) c p) :
    ∃ d q, At n d q ∧ stepP (d, q) = some (c, p) := by
  unfold At at h
  rw [runP_add] at h
  cases hn : runP n (init, 0) with
  | none => simp [hn] at h
  | some dq =>
    rcases dq with ⟨d, q⟩
    simp only [hn, Option.bind_some, runP] at h
    cases hs : stepP (d, q) with
    | none => simp [hs] at h
    | some x =>
      rw [hs] at h
      simp only [Option.bind_some, Option.some.injEq] at h
      subst h
      exact ⟨d, q, hn, hs⟩

private theorem step_into_B_left_cons {d c : Config}
    (h : stepP (d, 0) = some (c, 1)) (hB : c.state = B) :
    ∃ l0, c.left = s1 :: l0 := by
  rcases d with ⟨q, l, x, r⟩
  cases q <;> cases x <;> cases r <;> simp [stepP, coyote, move] at h <;>
    rcases h with ⟨rfl, _⟩ <;> simp_all

private theorem step_into_C_left_cons {d c : Config}
    (h : stepP (d, 0) = some (c, 1)) (hC : c.state = C) :
    ∃ l0, c.left = s2 :: l0 := by
  rcases d with ⟨q, l, x, r⟩
  cases q <;> cases x <;> cases r <;> simp [stepP, coyote, move] at h <;>
    rcases h with ⟨rfl, _⟩ <;> simp_all

private theorem step_left_head {c e : Config} {x : Sym} {l0 : List Sym}
    (h : stepP (c, 1) = some (e, 0)) (hl : c.left = x :: l0) : e.head = x := by
  rcases c with ⟨q, l, y, r⟩
  simp only at hl
  subst hl
  cases q <;> cases y <;> simp [stepP, coyote, move] at h <;>
    rcases h with ⟨rfl, _⟩ <;> rfl

private theorem cVisit_runP (x : Sym) (l : List Sym) (b : Sym) (r : List Sym) (hb : b ≠ s0) :
    runP 1 (⟨C, x :: l, s2, b :: r⟩, 1) = some (⟨A, s2 :: x :: l, b, r⟩, 2) ∧
    runP 2 (⟨C, x :: l, s2, b :: r⟩, 1) = some (⟨A, x :: l, s2, flipSym b :: r⟩, 1) ∧
    runP 3 (⟨C, x :: l, s2, b :: r⟩, 1) = some (⟨A, l, x, s1 :: flipSym b :: r⟩, 0) := by
  cases b with
  | s0 => exact absurd rfl hb
  | s1 => exact ⟨rfl, rfl, rfl⟩
  | s2 => exact ⟨rfl, rfl, rfl⟩

private theorem least_zero_after_aux (t : Nat) :
    ∀ k, (∃ j, 0 < j ∧ j ≤ k ∧ ∃ e, At (t + j) e 0) →
      ∃ m, 0 < m ∧ m ≤ k ∧ (∃ e, At (t + m) e 0) ∧
        ∀ j, 0 < j → j < m → ∀ f, ¬ At (t + j) f 0 := by
  intro k
  induction k with
  | zero =>
    rintro ⟨j, hj1, hj0, _⟩
    omega
  | succ k ih =>
    intro hex
    by_cases hprev : ∃ j, 0 < j ∧ j ≤ k ∧ ∃ e, At (t + j) e 0
    · obtain ⟨m, hmp, hmle, hme, hmin⟩ := ih hprev
      exact ⟨m, hmp, Nat.le_trans hmle (Nat.le_succ k), hme, hmin⟩
    · obtain ⟨j, hjp, hjle, hje⟩ := hex
      have hjeq : j = k + 1 := by
        by_cases hle : j ≤ k
        · exfalso; exact hprev ⟨j, hjp, hle, hje⟩
        · omega
      subst hjeq
      exact ⟨k + 1, by omega, Nat.le_refl _, hje, fun i hip hilt f hfi =>
        hprev ⟨i, hip, by omega, f, hfi⟩⟩

private theorem least_zero_after (t : Nat) (k : Nat) (hk : ∃ e, At (t + k) e 0) (hpos : 0 < k) :
    ∃ m, 0 < m ∧ m ≤ k ∧ (∃ e, At (t + m) e 0) ∧
      ∀ j, 0 < j → j < m → ∀ f, ¬ At (t + j) f 0 :=
  least_zero_after_aux t k ⟨k, hpos, Nat.le_refl k, hk⟩

private theorem stay_pos_before_zero {t m : Nat} {c0 : Config}
    (ht : At t c0 1)
    (hno0 : ∀ j, 0 < j → j < m → ∀ f, ¬ At (t + j) f 0) :
    ∀ j < m, ∀ f q, At (t + j) f q → 1 ≤ q := by
  intro j
  induction j with
  | zero =>
    intro _ f q hfq
    have ⟨_, hq⟩ := at_det ht hfq
    omega
  | succ j ih =>
    intro hj f q hfq
    obtain ⟨d, p, hdp, hstep⟩ := at_prev (n := t + j) hfq
    have hp : 1 ≤ p := ih (by omega) d p hdp
    have hdiff := stepP_pos_diff hstep
    have hne0 : q ≠ 0 := fun hq0 => hno0 (j + 1) (by omega) hj f (hq0 ▸ hfq)
    omega

private def GoodBEntry (t : Nat) : Prop :=
  17 ≤ t ∧ ∃ d c, At (t - 1) d 0 ∧ At t c 1 ∧ c.state = B ∧
    Counter (c.head :: c.right) ∧ c.head = s1

private theorem goodBEntry_17 : GoodBEntry 17 := by
  refine ⟨Nat.le_refl 17, ?_⟩
  have h17 : At 17 ⟨B, [s1, s2, s1], s1, [s2, s2]⟩ 1 := entry_17
  obtain ⟨d, q, hd, hstep⟩ := at_prev (n := 16) h17
  have hq : q = 0 := by
    have h16 : runP 16 (init, 0) = some (⟨A, [s2, s1], s0, [s1, s2, s2]⟩, 0) := by
      simp [runP, init, stepP, coyote, move]
    exact (at_det hd h16).2
  subst hq
  exact ⟨d, ⟨B, [s1, s2, s1], s1, [s2, s2]⟩, hd, h17, rfl, Counter.start, rfl⟩

private theorem cycle_step
    (hTrip : Targets.TripRule)
    (hBVisit : Targets.MachineVisitIsBVisit)
    (hDangerHalts : Targets.VisitDangerHalts)
    (hVisitWord : Targets.VisitWordCorrect)
    (hVisitShape : Targets.VisitWordShape)
    {t n : Nat} {dn cn : Config}
    (hg : GoodBEntry t) (hgt : t < n + 1)
    (hdn : At n dn 0) (hcn : At (n + 1) cn 1) :
    (cn.state = C ∧ cn.head = s2 ∧ cn.right ≠ [] ∧ cn.rightSym ≠ s0) ∨
    (∃ t', t < t' ∧ t' ≤ n + 1 ∧ GoodBEntry t') := by
  obtain ⟨ht17, d0, c0, hd0, hc0, hc0B, hc0Cnt, hc0Head⟩ := hg
  have htEq : (t - 1) + 1 = t := by omega
  have htn : t < n := by
    by_cases heq : t = n
    · subst heq
      have ⟨_, hp⟩ := at_det hc0 hdn
      omega
    · omega
  obtain ⟨m, hmpos, hmle, ⟨e, he⟩, hno0⟩ :=
    least_zero_after t (n - t) ⟨dn, by rwa [Nat.add_sub_cancel' (by omega)]⟩ (by omega)
  have hstay : ∀ j < m, ∀ f q, At (t + j) f q → 1 ≤ q := stay_pos_before_zero hc0 hno0
  -- Apply MachineVisitIsBVisit
  have hbv : BVisit (c0.head :: c0.right) e.right := by
    have hd0' : At (t - 1) d0 0 := hd0
    have hc0' : At ((t - 1) + 1) c0 1 := by rwa [htEq]
    have he' : At ((t - 1) + 1 + m) e 0 := by rwa [htEq]
    have hstay' : ∀ j < m, ∀ f q, At ((t - 1) + 1 + j) f q → 1 ≤ q := by
      intro j hj f q hfq; exact hstay j hj f q (by rwa [← htEq])
    exact hBVisit (t - 1) c0 d0 m e hd0' hc0' hc0B he' hstay'
  -- Entry word is zero-free and non-dangerous, so e.right = visitWord w = s2 :: b :: r
  have hzf : ∀ y ∈ c0.head :: c0.right, y ≠ s0 :=
    EntryWordsZeroFree (t - 1) c0 d0 hd0 (by rwa [htEq]) hc0B (by omega)
  have hnd : ¬ Dangerous (c0.head :: c0.right) :=
    hDangerHalts (c0.head :: c0.right) e.right hzf hbv
  have hbv' : BVisit (c0.head :: c0.right) (visitWord (c0.head :: c0.right)) :=
    hVisitWord (c0.head :: c0.right) hzf hnd
  have her : e.right = visitWord (c0.head :: c0.right) :=
    BVisitDeterministic _ _ _ hbv hbv'
  obtain ⟨b, r, hshape, hb⟩ := hVisitShape c0.right (by rwa [← hc0Head]) (by rwa [← hc0Head])
  have herShape : e.right = s2 :: b :: r := by
    rw [her, hc0Head]; exact hshape
  -- Determine e.head = s1 via RunFrameBack + left_len_run
  have hstep0 : stepP (d0, 0) = some (c0, 1) := at_step hd0 (by rwa [htEq])
  obtain ⟨l0, hl0⟩ := step_into_B_left_cons hstep0 hc0B
  obtain ⟨cprev, pprev, hcprev, hstepPrev⟩ := at_prev (n := t + (m - 1)) (by
    rwa [show t + (m - 1) + 1 = t + m by omega])
  have hpprev_ge : 1 ≤ pprev := hstay (m - 1) (by omega) cprev pprev hcprev
  have hpprev_diff := stepP_pos_diff hstepPrev
  have hpprev : pprev = 1 := by omega
  subst hpprev
  have hrunPrev : runP (m - 1) (⟨B, s1 :: l0, c0.head, c0.right⟩, 1) = some (cprev, 1) := by
    have hc0eq : c0 = ⟨B, s1 :: l0, c0.head, c0.right⟩ := by
      rcases c0 with ⟨q, l, x, r'⟩
      simp only at hc0B hl0
      subst hc0B hl0; rfl
    rw [← hc0eq]
    exact at_runP hc0 hcprev
  have hsafePrev : ∀ j ≤ m - 1, ∀ f q,
      runP j (⟨B, s1 :: l0, c0.head, c0.right⟩, 1) = some (f, q) → 1 ≤ q := by
    intro j hj f q hfq
    have hc0eq : c0 = ⟨B, s1 :: l0, c0.head, c0.right⟩ := by
      rcases c0 with ⟨q', l, x, r'⟩
      simp only at hc0B hl0
      subst hc0B hl0; rfl
    rw [← hc0eq] at hfq
    exact hstay j (by omega) f q (at_of_runP hc0 hfq)
  obtain ⟨ciso, hrunIso, hcprevEq, hsafeIso⟩ :=
    runP_frame_back (m - 1) B c0.head c0.right (s1 :: l0) cprev 1 hrunPrev hsafePrev
  have hisoLen : ciso.left.length = 0 := by
    have := left_len_run (m - 1) B c0.head c0.right ciso 1 hrunIso hsafeIso
    simpa using this
  have hisoNil : ciso.left = [] := List.eq_nil_of_length_eq_zero hisoLen
  have hcprevLeft : cprev.left = s1 :: l0 := by
    rw [hcprevEq, hisoNil, List.nil_append]
  have heHead : e.head = s1 := step_left_head hstepPrev hcprevLeft
  -- Apply TripRule at t + m to reach the C-entry
  obtain ⟨m1, e1, c1, hm1ge, he1, hc1, hstay1, hc1Word, hc1Case⟩ :=
    hTrip (t + (m - 1)) e cprev hcprev (by rwa [show t + (m - 1) + 1 = t + m by omega]) (by omega)
  have hc1C : c1.state = C := by
    rcases hc1Case with ⟨_, hC⟩ | ⟨h2, _⟩
    · exact hC
    · rw [heHead] at h2; cases h2
  have hc1Shape : c1.head = s2 ∧ c1.right = b :: r := by
    rw [herShape] at hc1Word
    injection hc1Word with h1 h2
    exact ⟨h1, h2⟩
  -- Check where n + 1 lies relative to m1 + 1
  have hm1le : m1 + 1 ≤ n + 1 := by
    by_cases hlt : n + 1 ≤ m1
    · exfalso
      have hge : t + m ≤ n + 1 := by omega
      have hle0 := hstay1 (n + 1) cn 1 (by omega) hlt hcn
      omega
    · omega
  by_cases heq1 : n + 1 = m1 + 1
  · left
    have ⟨hceq, _⟩ := at_det hcn (heq1 ▸ hc1)
    subst hceq
    refine ⟨hc1C, hc1Shape.1, ?_, ?_⟩
    · rw [hc1Shape.2]; exact List.cons_ne_nil b r
    · simp [Config.rightSym, hc1Shape.2, hb]
  · right
    -- Follow the 3-step C-visit from m1 + 1 to m1 + 4
    have hstep1 : stepP (e1, 0) = some (c1, 1) := at_step he1 hc1
    obtain ⟨l1, hl1⟩ := step_into_C_left_cons hstep1 hc1C
    have hc1eq : c1 = ⟨C, s2 :: l1, s2, b :: r⟩ := by
      rcases c1 with ⟨q, l, x, r'⟩
      simp only at hc1C hl1 hc1Shape
      obtain ⟨rfl, rfl⟩ := hc1Shape
      subst hc1C hl1; rfl
    obtain ⟨hcv1, hcv2, hcv3⟩ := cVisit_runP s2 l1 b r hb
    have hat_p1 : At (m1 + 2) ⟨A, s2 :: s2 :: l1, b, r⟩ 2 :=
      at_of_runP (n := m1 + 1) (m := 1) hc1 (hc1eq ▸ hcv1)
    have hat_p2 : At (m1 + 3) ⟨A, s2 :: l1, s2, flipSym b :: r⟩ 1 :=
      at_of_runP (n := m1 + 1) (m := 2) hc1 (hc1eq ▸ hcv2)
    have hat_p3 : At (m1 + 4) ⟨A, l1, s2, s1 :: flipSym b :: r⟩ 0 :=
      at_of_runP (n := m1 + 1) (m := 3) hc1 (hc1eq ▸ hcv3)
    -- Apply TripRule at m1 + 4 to reach the next B-entry
    obtain ⟨m2, e2, c2, hm2ge, he2, hc2, hstay2, hc2Word, hc2Case⟩ :=
      hTrip (m1 + 3) ⟨A, l1, s2, s1 :: flipSym b :: r⟩ ⟨A, s2 :: l1, s2, flipSym b :: r⟩
        hat_p2 hat_p3 (by omega)
    have hc2B : c2.state = B := by
      rcases hc2Case with ⟨h1, _⟩ | ⟨_, hB⟩
      · cases h1
      · exact hB
    have hc2Head : c2.head = s1 := by
      simp only at hc2Word
      injection hc2Word
    have hc2Cnt : Counter (c2.head :: c2.right) := by
      rw [hc2Word]
      have htick : Tick (c0.head :: c0.right) (s1 :: flipSym b :: r) := by
        refine ⟨e.right, hbv, ?_⟩
        rw [herShape]; rfl
      exact Counter.tick hc0Cnt htick
    -- Check m2 + 1 ≤ n + 1
    have hge4 : m1 + 4 ≤ n + 1 := by
      by_cases h1 : n = m1 + 1
      · exfalso; have ⟨_, hp⟩ := at_det (h1 ▸ hdn) hc1; omega
      · by_cases h2 : n = m1 + 2
        · exfalso; have ⟨_, hp⟩ := at_det (h2 ▸ hdn) hat_p1; omega
        · by_cases h3 : n = m1 + 3
          · exfalso; have ⟨_, hp⟩ := at_det (h3 ▸ hdn) hat_p2; omega
          · omega
    have hm2le : m2 + 1 ≤ n + 1 := by
      by_cases hlt : n + 1 ≤ m2
      · exfalso
        have hle0 := hstay2 (n + 1) cn 1 hge4 hlt hcn
        omega
      · omega
    refine ⟨m2 + 1, by omega, hm2le, by omega, e2, c2, ?_, hc2, hc2B, hc2Cnt, hc2Head⟩
    simpa using he2

private theorem entry_from_17
    (hTrip : Targets.TripRule)
    (hBVisit : Targets.MachineVisitIsBVisit)
    (hDangerHalts : Targets.VisitDangerHalts)
    (hVisitWord : Targets.VisitWordCorrect)
    (hVisitShape : Targets.VisitWordShape) :
    ∀ k t n dn cn, t + k = n + 1 → GoodBEntry t →
      At n dn 0 → At (n + 1) cn 1 →
      (cn.state = B ∧ Counter (cn.head :: cn.right)) ∨
      (cn.state = C ∧ cn.head = s2 ∧ cn.right ≠ [] ∧ cn.rightSym ≠ s0) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro t n dn cn htk hg hdn hcn
    cases k with
    | zero =>
      have hteq : t = n + 1 := by omega
      obtain ⟨_, _, c0, _, hc0, hc0B, hc0Cnt, _⟩ := hg
      have ⟨hceq, _⟩ := at_det hcn (hteq ▸ hc0)
      subst hceq
      exact Or.inl ⟨hc0B, hc0Cnt⟩
    | succ k' =>
      rcases cycle_step hTrip hBVisit hDangerHalts hVisitWord hVisitShape hg (by omega) hdn hcn with
        hC | ⟨t', htt', ht'le, hg'⟩
      · exact Or.inr hC
      · exact ih (n + 1 - t') (by omega) t' n dn cn (by omega) hg' hdn hcn

private theorem early_entry_shape (n : Nat) (c d : Config)
    (hd : At n d 0) (hc : At (n + 1) c 1) (h6 : 6 ≤ n + 1) (hlt : n + 1 < 17) :
    c.state = B ∨ (c.state = C ∧ c.head = s2 ∧ c.right ≠ [] ∧ c.rightSym ≠ s0) := by
  have hcases :
      n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨
      n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [At, runP, init, stepP, coyote, move] at hd hc;
     try (rcases hc with ⟨rfl, _⟩; right; decide))

theorem EntryShapeFromParts : Targets.EntryShapeFromParts := by
  intro hTrip hBVisit hDangerHalts hVisitWord hVisitShape n c d hd hc h6
  by_cases h17 : 17 ≤ n + 1
  · rcases entry_from_17 hTrip hBVisit hDangerHalts hVisitWord hVisitShape
        (n + 1 - 17) 17 n d c (by omega) goodBEntry_17 hd hc with
      ⟨hB, _⟩ | hC
    · exact Or.inl hB
    · exact Or.inr hC
  · exact early_entry_shape n c d hd hc h6 (by omega)

end WilyCoyote.Solved
