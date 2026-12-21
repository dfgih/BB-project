import DLBAParity.Lemmas
/-!
# DP-004 `BB1`

`BB_DLBA(1, 2) = 3`.

Lower bound: `champion1_halts` (3 steps, found by opfromthestart).
Upper bound: every 1-state DLBA has the exact same step behavior as one of 100
canonical 1-state machines (`2 × 2 × 5 × 5`). Every canonical machine either halts
within 3 steps (`run M 4 start = none`) or enters a cycle of length `1..6` by step 4,
hence can never halt after more than 3 steps.
-/

namespace DLBAParity.Solved

private def s0 : Fin 1 := ⟨0, by decide⟩

private def effLendVal : Option (Fin 1 × Cell × Dir) → Bool
  | some (_, .lend, .R) => true
  | _ => false

private def effRendVal : Option (Fin 1 × Cell × Dir) → Bool
  | some (_, .rend, .L) => true
  | _ => false

private def effWorkVal : Option (Fin 1 × Cell × Dir) → Option (Fin 2 × Dir)
  | some (_, .work b, d) => some (b, d)
  | _ => none

private def canon1 (tL tR : Bool) (t0 t1 : Option (Fin 2 × Dir)) : Machine 1 where
  δ _ c :=
    match c with
    | .lend => if tL then some (s0, .lend, .R) else none
    | .rend => if tR then some (s0, .rend, .L) else none
    | .work 0 => match t0 with | some (b, d) => some (s0, .work b, d) | none => none
    | .work 1 => match t1 with | some (b, d) => some (s0, .work b, d) | none => none

private theorem fin2_cases (a : Fin 2) : a = 0 ∨ a = 1 := by
  rcases a with ⟨v, hv⟩
  cases v with
  | zero => exact Or.inl rfl
  | succ v' =>
    cases v' with
    | zero => exact Or.inr rfl
    | succ _ => omega

private def stepWith (c : Config 1) (cur : Cell) (v : Option (Fin 1 × Cell × Dir)) : Option (Config 1) :=
  match v with
  | none => none
  | some (q', s, d) =>
    let tape? : Option (List (Fin 2)) :=
      match cur, s with
      | .lend, .lend => some c.tape
      | .rend, .rend => some c.tape
      | .work _, .work b => some (c.tape.set (c.head - 1) b)
      | _, _ => none
    match tape?, d with
    | none, _ => none
    | some t, .L => if c.head = 0 then none else some ⟨q', c.head - 1, t⟩
    | some t, .R => if c.head ≤ c.tape.length then some ⟨q', c.head + 1, t⟩ else none

private theorem stepWith_lend (c : Config 1) (hh : c.head = 0) (v : Option (Fin 1 × Cell × Dir)) :
    stepWith c .lend v =
      stepWith c .lend (if effLendVal v then some (s0, .lend, .R) else none) := by
  rcases v with _ | ⟨q', s, d⟩
  · rfl
  · have hq : q' = s0 := Subsingleton.elim _ _
    subst hq
    cases s <;> cases d <;> simp [stepWith, effLendVal, hh]

private theorem stepWith_rend (c : Config 1) (hgt : ¬ c.head ≤ c.tape.length)
    (v : Option (Fin 1 × Cell × Dir)) :
    stepWith c .rend v =
      stepWith c .rend (if effRendVal v then some (s0, .rend, .L) else none) := by
  rcases v with _ | ⟨q', s, d⟩
  · rfl
  · have hq : q' = s0 := Subsingleton.elim _ _
    subst hq
    cases s <;> cases d <;> simp [stepWith, effRendVal, hgt]

private theorem stepWith_work (c : Config 1) (a : Fin 2) (v : Option (Fin 1 × Cell × Dir)) :
    stepWith c (.work a) v =
      stepWith c (.work a) (match effWorkVal v with | some (b, d) => some (s0, .work b, d) | none => none) := by
  rcases v with _ | ⟨q', s, d⟩
  · rfl
  · have hq : q' = s0 := Subsingleton.elim _ _
    subst hq
    cases s <;> simp [stepWith, effWorkVal]

private def canonOf (M : Machine 1) : Machine 1 :=
  canon1 (effLendVal (M.δ s0 .lend)) (effRendVal (M.δ s0 .rend))
         (effWorkVal (M.δ s0 (.work 0))) (effWorkVal (M.δ s0 (.work 1)))

private theorem step_eq_canonOf (M : Machine 1) (c : Config 1) :
    step M c = step (canonOf M) c := by
  have hs : c.state = s0 := Subsingleton.elim _ _
  have h1 : step M c = stepWith c (read c) (M.δ s0 (read c)) := by
    dsimp only [step, stepWith]
    rw [hs]
    rcases M.δ s0 (read c) with _ | ⟨q', s, d⟩
    · rfl
    · cases read c <;> cases s <;> cases d <;> rfl
  have h2 : step (canonOf M) c = stepWith c (read c) ((canonOf M).δ s0 (read c)) := by
    dsimp only [step, stepWith]
    rw [hs]
    rcases (canonOf M).δ s0 (read c) with _ | ⟨q', s, d⟩
    · rfl
    · cases read c <;> cases s <;> cases d <;> rfl
  rw [h1, h2]
  cases hr : read c with
  | lend =>
    have hh : c.head = 0 := by
      simp only [read] at hr
      split at hr
      · assumption
      · split at hr <;> cases hr
    exact stepWith_lend c hh (M.δ s0 .lend)
  | rend =>
    have hgt : ¬ c.head ≤ c.tape.length := by
      simp only [read] at hr
      split at hr
      · cases hr
      · split at hr
        · cases hr
        · rename_i hne hget
          rw [List.getElem?_eq_none_iff] at hget
          omega
    exact stepWith_rend c hgt (M.δ s0 .rend)
  | work a =>
    rcases fin2_cases a with rfl | rfl
    · exact stepWith_work c 0 (M.δ s0 (.work 0))
    · exact stepWith_work c 1 (M.δ s0 (.work 1))

private theorem run_eq_canonOf (M : Machine 1) (t : Nat) (c : Config 1) :
    run M t c = run (canonOf M) t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    simp only [run, step_eq_canonOf M c]
    cases step (canonOf M) c with
    | none => rfl
    | some c' => exact ih c'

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

private def checkCanon1 (tL tR : Bool) (t0 t1 : Option (Fin 2 × Dir)) : Bool :=
  let M := canon1 tL tR t0 t1
  match run M 4 (bbStart 1 (by decide)) with
  | none => true
  | some c4 =>
    (List.range' 1 6).any fun k => run M k c4 == some c4

private def allOpt : List (Option (Fin 2 × Dir)) :=
  [none, some (0, .L), some (0, .R), some (1, .L), some (1, .R)]

private theorem mem_allOpt (x : Option (Fin 2 × Dir)) : x ∈ allOpt := by
  rcases x with _ | ⟨b, d⟩
  · decide
  · rcases fin2_cases b with rfl | rfl <;> cases d <;> decide

private theorem all_canon1_ok :
    [false, true].all (fun tL =>
      [false, true].all (fun tR =>
        allOpt.all (fun t0 =>
          allOpt.all (fun t1 => checkCanon1 tL tR t0 t1)))) = true := by
  decide

private theorem checkCanon1_true (tL tR : Bool) (t0 t1 : Option (Fin 2 × Dir)) :
    checkCanon1 tL tR t0 t1 = true := by
  have h := all_canon1_ok
  rw [List.all_eq_true] at h
  have h1 := h tL (by cases tL <;> decide)
  rw [List.all_eq_true] at h1
  have h2 := h1 tR (by cases tR <;> decide)
  rw [List.all_eq_true] at h2
  have h3 := h2 t0 (mem_allOpt t0)
  rw [List.all_eq_true] at h3
  exact h3 t1 (mem_allOpt t1)

theorem BB1 : DLBAParity.Targets.BB1 := by
  refine ⟨by decide, ⟨champion1, champion1_halts⟩, ?_⟩
  intro M t ht
  by_cases hle : t ≤ 3
  · exact hle
  · exfalso
    have hge : 4 ≤ t := by omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
    have htC : HaltsAt (canonOf M) (bbStart 1 (by decide)) (4 + r) := by
      rcases ht with ⟨c', hrun, hstep⟩
      rw [run_eq_canonOf] at hrun
      rw [step_eq_canonOf] at hstep
      exact ⟨c', hrun, hstep⟩
    have hchk := checkCanon1_true (effLendVal (M.δ s0 .lend)) (effRendVal (M.δ s0 .rend))
                                  (effWorkVal (M.δ s0 (.work 0))) (effWorkVal (M.δ s0 (.work 1)))
    unfold checkCanon1 at hchk
    change (match run (canonOf M) 4 (bbStart 1 (by decide)) with
            | none => true
            | some c4 => (List.range' 1 6).any fun k => run (canonOf M) k c4 == some c4) = true at hchk
    cases h4 : run (canonOf M) 4 (bbStart 1 (by decide)) with
    | none =>
      rcases htC with ⟨c', hrun, _⟩
      rw [run_add, h4] at hrun
      simp at hrun
    | some c4 =>
      rw [h4] at hchk
      simp only [List.any_eq_true, beq_iff_eq] at hchk
      obtain ⟨k, hkmem, hkcyc⟩ := hchk
      have hkpos : 0 < k := by
        simp only [List.mem_range'] at hkmem
        omega
      rcases htC with ⟨c', hrun, hstep⟩
      rw [run_add, h4] at hrun
      exact no_halt_from_cycle (canonOf M) c4 k hkpos hkcyc r ⟨c', hrun, hstep⟩

end DLBAParity.Solved
