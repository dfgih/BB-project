import DLBAParity.Lemmas
/-!
# DP-005 `BB2`

`BB_DLBA(2, 2) = 19`.

Lower bound: `champion2_halts` (19 steps, found by opfromthestart).
Upper bound: Tree Normal Form (TNF) exhaustive verification over all canonical
2-state DLBAs starting from `bbStart 2`. Branching lazily on each `(state, cell)`
transition when first reached yields 9,496 TNF nodes (2,323 halting leaves all with
`≤ 19` steps, and 4,850 cycling leaves).
-/

namespace DLBAParity.Solved

private theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨v, hv⟩
  cases v with
  | zero => exact Or.inl rfl
  | succ v' =>
    cases v' with
    | zero => exact Or.inr rfl
    | succ _ => omega

private def effLend2 : Option (Fin 2 × Cell × Dir) → Option (Fin 2)
  | some (q', .lend, .R) => some q'
  | _ => none

private def effRend2 : Option (Fin 2 × Cell × Dir) → Option (Fin 2)
  | some (q', .rend, .L) => some q'
  | _ => none

private def effWork2 : Option (Fin 2 × Cell × Dir) → Option (Fin 2 × Fin 2 × Dir)
  | some (q', .work b, d) => some (q', b, d)
  | _ => none

private structure Partial2 where
  l0 : Option (Option (Fin 2))
  l1 : Option (Option (Fin 2))
  r0 : Option (Option (Fin 2))
  r1 : Option (Option (Fin 2))
  w00 : Option (Option (Fin 2 × Fin 2 × Dir))
  w01 : Option (Option (Fin 2 × Fin 2 × Dir))
  w10 : Option (Option (Fin 2 × Fin 2 × Dir))
  w11 : Option (Option (Fin 2 × Fin 2 × Dir))

private def Partial2.empty : Partial2 :=
  ⟨none, none, none, none, none, none, none, none⟩

private def Agrees (M : Machine 2) (P : Partial2) : Prop :=
  (∀ v, P.l0 = some v → effLend2 (M.δ 0 .lend) = v) ∧
  (∀ v, P.l1 = some v → effLend2 (M.δ 1 .lend) = v) ∧
  (∀ v, P.r0 = some v → effRend2 (M.δ 0 .rend) = v) ∧
  (∀ v, P.r1 = some v → effRend2 (M.δ 1 .rend) = v) ∧
  (∀ v, P.w00 = some v → effWork2 (M.δ 0 (.work 0)) = v) ∧
  (∀ v, P.w01 = some v → effWork2 (M.δ 0 (.work 1)) = v) ∧
  (∀ v, P.w10 = some v → effWork2 (M.δ 1 (.work 0)) = v) ∧
  (∀ v, P.w11 = some v → effWork2 (M.δ 1 (.work 1)) = v)

private structure Cfg2 where
  st : Fin 2
  hd : Fin 4
  t0 : Fin 2
  t1 : Fin 2
  deriving DecidableEq

private def Cfg2.start : Cfg2 := ⟨0, ⟨1, by decide⟩, 0, 0⟩

private def Cfg2.toConfig (c : Cfg2) : Config 2 :=
  ⟨c.st, c.hd.val, [c.t0, c.t1]⟩

private def Cfg2.readCell (c : Cfg2) : Cell :=
  match c.hd.val with
  | 0 => .lend
  | 1 => .work c.t0
  | 2 => .work c.t1
  | _ => .rend

private theorem Cfg2.read_toConfig (c : Cfg2) : read c.toConfig = c.readCell := by
  rcases c with ⟨st, ⟨h, hh⟩, t0, t1⟩
  match h, hh with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

private def stepLend2 (act : Option (Fin 2)) (c : Cfg2) : Option Cfg2 :=
  match act with
  | none => none
  | some q' => some ⟨q', ⟨1, by decide⟩, c.t0, c.t1⟩

private def stepRend2 (act : Option (Fin 2)) (c : Cfg2) : Option Cfg2 :=
  match act with
  | none => none
  | some q' => some ⟨q', ⟨2, by decide⟩, c.t0, c.t1⟩

private def stepWork1 (act : Option (Fin 2 × Fin 2 × Dir)) (c : Cfg2) : Option Cfg2 :=
  match act with
  | none => none
  | some (q', b, .L) => some ⟨q', ⟨0, by decide⟩, b, c.t1⟩
  | some (q', b, .R) => some ⟨q', ⟨2, by decide⟩, b, c.t1⟩

private def stepWork2 (act : Option (Fin 2 × Fin 2 × Dir)) (c : Cfg2) : Option Cfg2 :=
  match act with
  | none => none
  | some (q', b, .L) => some ⟨q', ⟨1, by decide⟩, c.t0, b⟩
  | some (q', b, .R) => some ⟨q', ⟨3, by decide⟩, c.t0, b⟩

private theorem step_toConfig_lend (M : Machine 2) (c : Cfg2) (hh : c.hd.val = 0) :
    step M c.toConfig = (stepLend2 (effLend2 (M.δ c.st .lend)) c).map Cfg2.toConfig := by
  have hr : read c.toConfig = .lend := by simp [Cfg2.read_toConfig, Cfg2.readCell, hh]
  unfold step
  rw [hr]
  simp only [Cfg2.toConfig, hh]
  rcases M.δ c.st .lend with _ | ⟨q', s, d⟩
  · rfl
  · cases s <;> cases d <;> rfl

private theorem step_toConfig_rend (M : Machine 2) (c : Cfg2) (hh : c.hd.val = 3) :
    step M c.toConfig = (stepRend2 (effRend2 (M.δ c.st .rend)) c).map Cfg2.toConfig := by
  have hr : read c.toConfig = .rend := by simp [Cfg2.read_toConfig, Cfg2.readCell, hh]
  unfold step
  rw [hr]
  simp only [Cfg2.toConfig, hh]
  rcases M.δ c.st .rend with _ | ⟨q', s, d⟩
  · rfl
  · cases s <;> cases d <;> rfl

private theorem step_toConfig_work1 (M : Machine 2) (c : Cfg2) (hh : c.hd.val = 1) :
    step M c.toConfig = (stepWork1 (effWork2 (M.δ c.st (.work c.t0))) c).map Cfg2.toConfig := by
  have hr : read c.toConfig = .work c.t0 := by simp [Cfg2.read_toConfig, Cfg2.readCell, hh]
  unfold step
  rw [hr]
  simp only [Cfg2.toConfig, hh]
  rcases M.δ c.st (.work c.t0) with _ | ⟨q', s, d⟩
  · rfl
  · cases s <;> cases d <;> rfl

private theorem step_toConfig_work2 (M : Machine 2) (c : Cfg2) (hh : c.hd.val = 2) :
    step M c.toConfig = (stepWork2 (effWork2 (M.δ c.st (.work c.t1))) c).map Cfg2.toConfig := by
  have hr : read c.toConfig = .work c.t1 := by simp [Cfg2.read_toConfig, Cfg2.readCell, hh]
  unfold step
  rw [hr]
  simp only [Cfg2.toConfig, hh]
  rcases M.δ c.st (.work c.t1) with _ | ⟨q', s, d⟩
  · rfl
  · cases s <;> cases d <;> rfl

private def allEnd : List (Option (Fin 2)) := [none, some 0, some 1]

private def allWork : List (Option (Fin 2 × Fin 2 × Dir)) :=
  [none,
   some (0, 0, .L), some (0, 0, .R), some (0, 1, .L), some (0, 1, .R),
   some (1, 0, .L), some (1, 0, .R), some (1, 1, .L), some (1, 1, .R)]

private theorem mem_allEnd (x : Option (Fin 2)) : x ∈ allEnd := by
  rcases x with _ | q
  · decide
  · rcases fin2_cases q with rfl | rfl <;> decide

private theorem mem_allWork (x : Option (Fin 2 × Fin 2 × Dir)) : x ∈ allWork := by
  rcases x with _ | ⟨q, b, d⟩
  · decide
  · rcases fin2_cases q with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;> cases d <;> decide

private def checkNext (check : Partial2 → Cfg2 → List Cfg2 → Nat → Bool)
    (P : Partial2) (next : Option Cfg2) (hist : List Cfg2) (steps : Nat) : Bool :=
  match next with
  | none => decide (steps ≤ 19)
  | some c' =>
    if c' ∈ hist then true
    else check P c' (c' :: hist) (steps + 1)

private def checkTNF : Nat → Partial2 → Cfg2 → List Cfg2 → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, P, c, hist, steps =>
    match c.hd.val with
    | 0 =>
      if c.st == 0 then
        match P.l0 with
        | some act => checkNext (checkTNF fuel) P (stepLend2 act c) hist steps
        | none => allEnd.all fun act => checkTNF fuel { P with l0 := some act } c hist steps
      else
        match P.l1 with
        | some act => checkNext (checkTNF fuel) P (stepLend2 act c) hist steps
        | none => allEnd.all fun act => checkTNF fuel { P with l1 := some act } c hist steps
    | 1 =>
      if c.st == 0 then
        if c.t0 == 0 then
          match P.w00 with
          | some act => checkNext (checkTNF fuel) P (stepWork1 act c) hist steps
          | none => allWork.all fun act => checkTNF fuel { P with w00 := some act } c hist steps
        else
          match P.w01 with
          | some act => checkNext (checkTNF fuel) P (stepWork1 act c) hist steps
          | none => allWork.all fun act => checkTNF fuel { P with w01 := some act } c hist steps
      else
        if c.t0 == 0 then
          match P.w10 with
          | some act => checkNext (checkTNF fuel) P (stepWork1 act c) hist steps
          | none => allWork.all fun act => checkTNF fuel { P with w10 := some act } c hist steps
        else
          match P.w11 with
          | some act => checkNext (checkTNF fuel) P (stepWork1 act c) hist steps
          | none => allWork.all fun act => checkTNF fuel { P with w11 := some act } c hist steps
    | 2 =>
      if c.st == 0 then
        if c.t1 == 0 then
          match P.w00 with
          | some act => checkNext (checkTNF fuel) P (stepWork2 act c) hist steps
          | none => allWork.all fun act => checkTNF fuel { P with w00 := some act } c hist steps
        else
          match P.w01 with
          | some act => checkNext (checkTNF fuel) P (stepWork2 act c) hist steps
          | none => allWork.all fun act => checkTNF fuel { P with w01 := some act } c hist steps
      else
        if c.t1 == 0 then
          match P.w10 with
          | some act => checkNext (checkTNF fuel) P (stepWork2 act c) hist steps
          | none => allWork.all fun act => checkTNF fuel { P with w10 := some act } c hist steps
        else
          match P.w11 with
          | some act => checkNext (checkTNF fuel) P (stepWork2 act c) hist steps
          | none => allWork.all fun act => checkTNF fuel { P with w11 := some act } c hist steps
    | _ =>
      if c.st == 0 then
        match P.r0 with
        | some act => checkNext (checkTNF fuel) P (stepRend2 act c) hist steps
        | none => allEnd.all fun act => checkTNF fuel { P with r0 := some act } c hist steps
      else
        match P.r1 with
        | some act => checkNext (checkTNF fuel) P (stepRend2 act c) hist steps
        | none => allEnd.all fun act => checkTNF fuel { P with r1 := some act } c hist steps

private theorem tnf_branch_0 : checkTNF 41 { Partial2.empty with w00 := some none } Cfg2.start [Cfg2.start] 0 = true := by decide
private theorem tnf_branch_1 : checkTNF 41 { Partial2.empty with w00 := some (some (0, 0, .L)) } Cfg2.start [Cfg2.start] 0 = true := by decide
private theorem tnf_branch_2 : checkTNF 41 { Partial2.empty with w00 := some (some (0, 0, .R)) } Cfg2.start [Cfg2.start] 0 = true := by decide
private theorem tnf_branch_3 : checkTNF 41 { Partial2.empty with w00 := some (some (0, 1, .L)) } Cfg2.start [Cfg2.start] 0 = true := by decide
private theorem tnf_branch_4 : checkTNF 41 { Partial2.empty with w00 := some (some (0, 1, .R)) } Cfg2.start [Cfg2.start] 0 = true := by decide
private theorem tnf_branch_5 : checkTNF 41 { Partial2.empty with w00 := some (some (1, 0, .L)) } Cfg2.start [Cfg2.start] 0 = true := by decide
private theorem tnf_branch_6 : checkTNF 41 { Partial2.empty with w00 := some (some (1, 0, .R)) } Cfg2.start [Cfg2.start] 0 = true := by decide
private theorem tnf_branch_7 : checkTNF 41 { Partial2.empty with w00 := some (some (1, 1, .L)) } Cfg2.start [Cfg2.start] 0 = true := by decide
private theorem tnf_branch_8 : checkTNF 41 { Partial2.empty with w00 := some (some (1, 1, .R)) } Cfg2.start [Cfg2.start] 0 = true := by decide

private theorem tnf_bb2_ok :
    checkTNF 42 Partial2.empty Cfg2.start [Cfg2.start] 0 = true := by
  show (allWork.all fun act => checkTNF 41 { Partial2.empty with w00 := some act } Cfg2.start [Cfg2.start] 0) = true
  simp only [allWork, List.all_cons, List.all_nil, Bool.and_true,
    tnf_branch_0, tnf_branch_1, tnf_branch_2, tnf_branch_3, tnf_branch_4,
    tnf_branch_5, tnf_branch_6, tnf_branch_7, tnf_branch_8]

private theorem no_halt_from_cycle {q : Nat} (M : Machine q) (c : Config q) (k : Nat)
    (hk : 0 < k) (hcyc : run M k c = some c) : ∀ t, ¬ HaltsAt M c t := by
  have hmod : ∀ m, ∃ d, run M m c = some d := by
    intro m
    refine Nat.strongRecOn (motive := fun m => ∃ d, run M m c = some d) m ?_
    intro m ih
    by_cases hlt : m < k
    · have hle : m ≤ k := Nat.le_of_lt hlt
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
      rw [hr, run_add] at hcyc
      cases hrm : run M m c with
      | none => simp [hrm] at hcyc
      | some d => exact ⟨d, rfl⟩
    · have hge : k ≤ m := Nat.le_of_not_lt hlt
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hge
      have hrlt : r < m := by omega
      obtain ⟨d, hd⟩ := ih r hrlt
      rw [hr, run_add, hcyc]
      exact ⟨d, hd⟩
  intro t ⟨c', hrt, hst⟩
  obtain ⟨d, hd⟩ := hmod (t + 1)
  rw [run_add, hrt] at hd
  simp [run, hst] at hd

private theorem haltsAt_unique {q : Nat} {M : Machine q} {c : Config q} {t1 t2 : Nat}
    (h1 : HaltsAt M c t1) (h2 : HaltsAt M c t2) : t1 = t2 := by
  rcases h1 with ⟨c1, hr1, hs1⟩
  rcases h2 with ⟨c2, hr2, hs2⟩
  by_cases hlt : t1 < t2
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show t1 + 1 ≤ t2 by omega)
    rw [hr, run_add, run_add, hr1] at hr2
    simp [run, hs1] at hr2
  · by_cases hgt : t2 < t1
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show t2 + 1 ≤ t1 by omega)
      rw [hr, run_add, run_add, hr2] at hr1
      simp [run, hs2] at hr1
    · omega

private theorem checkNext_sound
    {M : Machine 2} {P : Partial2} {c : Cfg2} {next : Option Cfg2}
    {hist : List Cfg2} {steps : Nat}
    {check : Partial2 → Cfg2 → List Cfg2 → Nat → Bool}
    (hih : ∀ P' c' hist' steps', Agrees M P' →
      run M steps' (bbStart 2 (by decide)) = some c'.toConfig →
      (∀ d ∈ hist', ∃ s ≤ steps', run M s (bbStart 2 (by decide)) = some d.toConfig) →
      check P' c' hist' steps' = true →
      ∀ t, HaltsAt M (bbStart 2 (by decide)) t → t ≤ 19)
    (hP : Agrees M P)
    (hrun : run M steps (bbStart 2 (by decide)) = some c.toConfig)
    (hhist : ∀ d ∈ hist, ∃ s ≤ steps, run M s (bbStart 2 (by decide)) = some d.toConfig)
    (hstep : step M c.toConfig = next.map Cfg2.toConfig)
    (hchk : checkNext check P next hist steps = true) :
    ∀ t, HaltsAt M (bbStart 2 (by decide)) t → t ≤ 19 := by
  intro t ht
  unfold checkNext at hchk
  cases next with
  | none =>
    simp only [Option.map_none] at hstep
    have hsteps : HaltsAt M (bbStart 2 (by decide)) steps := ⟨c.toConfig, hrun, hstep⟩
    have heq : t = steps := haltsAt_unique ht hsteps
    subst heq
    exact of_decide_eq_true hchk
  | some c' =>
    simp only [Option.map_some] at hstep
    have hrun' : run M (steps + 1) (bbStart 2 (by decide)) = some c'.toConfig := by
      rw [run_add, hrun]
      simp [run, hstep]
    by_cases hmem : c' ∈ hist
    · exfalso
      obtain ⟨s, hsle, hsrun⟩ := hhist c' hmem
      have hdiff : 0 < steps + 1 - s := by omega
      have hcyc : run M (steps + 1 - s) c'.toConfig = some c'.toConfig := by
        have hsum : s + (steps + 1 - s) = steps + 1 := by omega
        rw [← hsum, run_add, hsrun] at hrun'
        exact hrun'
      by_cases hts : t < s
      · rcases ht with ⟨ct, hrt, hst⟩
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show t + 1 ≤ s by omega)
        rw [hr, run_add, run_add, hrt] at hsrun
        simp [run, hst] at hsrun
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show s ≤ t by omega)
        rcases ht with ⟨ct, hrt, hst⟩
        rw [hr, run_add, hsrun] at hrt
        exact no_halt_from_cycle M c'.toConfig (steps + 1 - s) hdiff hcyc r ⟨ct, hrt, hst⟩
    · simp only [hmem, ↓reduceIte] at hchk
      have hhist' : ∀ d ∈ c' :: hist, ∃ s ≤ steps + 1, run M s (bbStart 2 (by decide)) = some d.toConfig := by
        intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd'
        · exact ⟨steps + 1, Nat.le_refl _, hrun'⟩
        · obtain ⟨s, hs, hsr⟩ := hhist d hd'
          exact ⟨s, by omega, hsr⟩
      exact hih P c' (c' :: hist) (steps + 1) hP hrun' hhist' hchk t ht

private theorem checkTNF_sound (fuel : Nat) (M : Machine 2) :
    ∀ P c hist steps,
      Agrees M P →
      run M steps (bbStart 2 (by decide)) = some c.toConfig →
      (∀ d ∈ hist, ∃ s ≤ steps, run M s (bbStart 2 (by decide)) = some d.toConfig) →
      checkTNF fuel P c hist steps = true →
      ∀ t, HaltsAt M (bbStart 2 (by decide)) t → t ≤ 19 := by
  induction fuel with
  | zero =>
    intro P c hist steps _ _ _ hchk
    simp [checkTNF] at hchk
  | succ fuel ih =>
    intro P c hist steps hP hrun hhist hchk
    rcases hP with ⟨hl0, hl1, hr0, hr1, hw00, hw01, hw10, hw11⟩
    have hPfull : Agrees M P := ⟨hl0, hl1, hr0, hr1, hw00, hw01, hw10, hw11⟩
    rcases c with ⟨st, ⟨h, hh⟩, t0, t1⟩
    match h, hh with
    | 0, hh =>
      have hst_step := step_toConfig_lend M ⟨st, ⟨0, hh⟩, t0, t1⟩ rfl
      rcases fin2_cases st with rfl | rfl
      · simp only [checkTNF, beq_self_eq_true, ↓reduceIte] at hchk
        cases hpl : P.l0 with
        | some act =>
          rw [hpl] at hchk
          have heq := hl0 act hpl
          rw [heq] at hst_step
          exact checkNext_sound (ih) hPfull hrun hhist hst_step hchk
        | none =>
          rw [hpl, List.all_eq_true] at hchk
          have hsub := hchk (effLend2 (M.δ 0 .lend)) (mem_allEnd _)
          refine ih { P with l0 := some (effLend2 (M.δ 0 .lend)) } _ hist steps ?_ hrun hhist hsub
          refine ⟨fun v hv => by cases hv; rfl, hl1, hr0, hr1, hw00, hw01, hw10, hw11⟩
      · simp only [checkTNF, show ((1 : Fin 2) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hpl : P.l1 with
        | some act =>
          rw [hpl] at hchk
          have heq := hl1 act hpl
          rw [heq] at hst_step
          exact checkNext_sound (ih) hPfull hrun hhist hst_step hchk
        | none =>
          rw [hpl, List.all_eq_true] at hchk
          have hsub := hchk (effLend2 (M.δ 1 .lend)) (mem_allEnd _)
          refine ih { P with l1 := some (effLend2 (M.δ 1 .lend)) } _ hist steps ?_ hrun hhist hsub
          refine ⟨hl0, fun v hv => by cases hv; rfl, hr0, hr1, hw00, hw01, hw10, hw11⟩
    | 1, hh =>
      have hst_step := step_toConfig_work1 M ⟨st, ⟨1, hh⟩, t0, t1⟩ rfl
      rcases fin2_cases st with rfl | rfl <;> rcases fin2_cases t0 with rfl | rfl
      · simp only [checkTNF, beq_self_eq_true, ↓reduceIte] at hchk
        cases hpw : P.w00 with
        | some act =>
          rw [hpw] at hchk; rw [hw00 act hpw] at hst_step
          exact checkNext_sound ih hPfull hrun hhist hst_step hchk
        | none =>
          rw [hpw, List.all_eq_true] at hchk
          refine ih { P with w00 := some (effWork2 (M.δ 0 (.work 0))) } _ hist steps
            ⟨hl0, hl1, hr0, hr1, fun v hv => by cases hv; rfl, hw01, hw10, hw11⟩
            hrun hhist (hchk _ (mem_allWork _))
      · simp only [checkTNF, beq_self_eq_true, show ((1 : Fin 2) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hpw : P.w01 with
        | some act =>
          rw [hpw] at hchk; rw [hw01 act hpw] at hst_step
          exact checkNext_sound ih hPfull hrun hhist hst_step hchk
        | none =>
          rw [hpw, List.all_eq_true] at hchk
          refine ih { P with w01 := some (effWork2 (M.δ 0 (.work 1))) } _ hist steps
            ⟨hl0, hl1, hr0, hr1, hw00, fun v hv => by cases hv; rfl, hw10, hw11⟩
            hrun hhist (hchk _ (mem_allWork _))
      · simp only [checkTNF, beq_self_eq_true, show ((1 : Fin 2) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hpw : P.w10 with
        | some act =>
          rw [hpw] at hchk; rw [hw10 act hpw] at hst_step
          exact checkNext_sound ih hPfull hrun hhist hst_step hchk
        | none =>
          rw [hpw, List.all_eq_true] at hchk
          refine ih { P with w10 := some (effWork2 (M.δ 1 (.work 0))) } _ hist steps
            ⟨hl0, hl1, hr0, hr1, hw00, hw01, fun v hv => by cases hv; rfl, hw11⟩
            hrun hhist (hchk _ (mem_allWork _))
      · simp only [checkTNF, show ((1 : Fin 2) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hpw : P.w11 with
        | some act =>
          rw [hpw] at hchk; rw [hw11 act hpw] at hst_step
          exact checkNext_sound ih hPfull hrun hhist hst_step hchk
        | none =>
          rw [hpw, List.all_eq_true] at hchk
          refine ih { P with w11 := some (effWork2 (M.δ 1 (.work 1))) } _ hist steps
            ⟨hl0, hl1, hr0, hr1, hw00, hw01, hw10, fun v hv => by cases hv; rfl⟩
            hrun hhist (hchk _ (mem_allWork _))
    | 2, hh =>
      have hst_step := step_toConfig_work2 M ⟨st, ⟨2, hh⟩, t0, t1⟩ rfl
      rcases fin2_cases st with rfl | rfl <;> rcases fin2_cases t1 with rfl | rfl
      · simp only [checkTNF, beq_self_eq_true, ↓reduceIte] at hchk
        cases hpw : P.w00 with
        | some act =>
          rw [hpw] at hchk; rw [hw00 act hpw] at hst_step
          exact checkNext_sound ih hPfull hrun hhist hst_step hchk
        | none =>
          rw [hpw, List.all_eq_true] at hchk
          refine ih { P with w00 := some (effWork2 (M.δ 0 (.work 0))) } _ hist steps
            ⟨hl0, hl1, hr0, hr1, fun v hv => by cases hv; rfl, hw01, hw10, hw11⟩
            hrun hhist (hchk _ (mem_allWork _))
      · simp only [checkTNF, beq_self_eq_true, show ((1 : Fin 2) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hpw : P.w01 with
        | some act =>
          rw [hpw] at hchk; rw [hw01 act hpw] at hst_step
          exact checkNext_sound ih hPfull hrun hhist hst_step hchk
        | none =>
          rw [hpw, List.all_eq_true] at hchk
          refine ih { P with w01 := some (effWork2 (M.δ 0 (.work 1))) } _ hist steps
            ⟨hl0, hl1, hr0, hr1, hw00, fun v hv => by cases hv; rfl, hw10, hw11⟩
            hrun hhist (hchk _ (mem_allWork _))
      · simp only [checkTNF, beq_self_eq_true, show ((1 : Fin 2) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hpw : P.w10 with
        | some act =>
          rw [hpw] at hchk; rw [hw10 act hpw] at hst_step
          exact checkNext_sound ih hPfull hrun hhist hst_step hchk
        | none =>
          rw [hpw, List.all_eq_true] at hchk
          refine ih { P with w10 := some (effWork2 (M.δ 1 (.work 0))) } _ hist steps
            ⟨hl0, hl1, hr0, hr1, hw00, hw01, fun v hv => by cases hv; rfl, hw11⟩
            hrun hhist (hchk _ (mem_allWork _))
      · simp only [checkTNF, show ((1 : Fin 2) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hpw : P.w11 with
        | some act =>
          rw [hpw] at hchk; rw [hw11 act hpw] at hst_step
          exact checkNext_sound ih hPfull hrun hhist hst_step hchk
        | none =>
          rw [hpw, List.all_eq_true] at hchk
          refine ih { P with w11 := some (effWork2 (M.δ 1 (.work 1))) } _ hist steps
            ⟨hl0, hl1, hr0, hr1, hw00, hw01, hw10, fun v hv => by cases hv; rfl⟩
            hrun hhist (hchk _ (mem_allWork _))
    | 3, hh =>
      have hst_step := step_toConfig_rend M ⟨st, ⟨3, hh⟩, t0, t1⟩ rfl
      rcases fin2_cases st with rfl | rfl
      · simp only [checkTNF, beq_self_eq_true, ↓reduceIte] at hchk
        cases hpr : P.r0 with
        | some act =>
          rw [hpr] at hchk; rw [hr0 act hpr] at hst_step
          exact checkNext_sound ih hPfull hrun hhist hst_step hchk
        | none =>
          rw [hpr, List.all_eq_true] at hchk
          refine ih { P with r0 := some (effRend2 (M.δ 0 .rend)) } _ hist steps
            ⟨hl0, hl1, fun v hv => by cases hv; rfl, hr1, hw00, hw01, hw10, hw11⟩
            hrun hhist (hchk _ (mem_allEnd _))
      · simp only [checkTNF, show ((1 : Fin 2) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hpr : P.r1 with
        | some act =>
          rw [hpr] at hchk; rw [hr1 act hpr] at hst_step
          exact checkNext_sound ih hPfull hrun hhist hst_step hchk
        | none =>
          rw [hpr, List.all_eq_true] at hchk
          refine ih { P with r1 := some (effRend2 (M.δ 1 .rend)) } _ hist steps
            ⟨hl0, hl1, hr0, fun v hv => by cases hv; rfl, hw00, hw01, hw10, hw11⟩
            hrun hhist (hchk _ (mem_allEnd _))

theorem BB2 : DLBAParity.Targets.BB2 := by
  refine ⟨by decide, ⟨champion2, champion2_halts⟩, ?_⟩
  intro M
  refine checkTNF_sound 42 M Partial2.empty Cfg2.start [Cfg2.start] 0 ?_ rfl ?_ tnf_bb2_ok
  · exact ⟨(fun _ h => by cases h), (fun _ h => by cases h),
           (fun _ h => by cases h), (fun _ h => by cases h),
           (fun _ h => by cases h), (fun _ h => by cases h),
           (fun _ h => by cases h), (fun _ h => by cases h)⟩
  · intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact ⟨0, Nat.le_refl 0, rfl⟩

end DLBAParity.Solved
