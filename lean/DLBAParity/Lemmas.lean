import DLBAParity.Targets
/-!
# DLBA parity: proved lemmas

Facts anyone can use in a proof: `import DLBAParity.Lemmas`.
-/
namespace DLBAParity

/-- Build a machine from a table: one row per state, four entries per row (left end
marker, work 0, work 1, right end marker); an entry gives (next state, symbol written,
move). Out-of-range next states count as undefined entries. -/
def Machine.ofTable {q : Nat} (rows : List (List (Option (Nat × Cell × Dir)))) : Machine q where
  δ s c :=
    let i := match c with | .lend => 0 | .work 0 => 1 | .work 1 => 2 | .rend => 3
    match (rows.getD s.val []).getD i none with
    | some (q', w, d) => if h : q' < q then some (⟨q', h⟩, w, d) else none
    | none => none

/-- Running `a + b` steps is running `a` steps, then `b`. -/
theorem run_add {q : Nat} (M : Machine q) (a b : Nat) (c : Config q) :
    run M (a + b) c = (run M a c).bind (run M b) := by
  induction a generalizing c with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [run]
    cases step M c with
    | none => rfl
    | some c' => simpa using ih c'

/-- A machine halts after at most one number of steps. -/
theorem haltsAt_unique {q : Nat} (M : Machine q) (c : Config q) (s t : Nat)
    (hs : HaltsAt M c s) (ht : HaltsAt M c t) : s = t := by
  obtain ⟨cs, hrs, hss⟩ := hs
  obtain ⟨ct, hrt, hst⟩ := ht
  have key : ∀ a b, HaltsAt M c a → ∀ d, run M (a + (b + 1)) c ≠ some d := by
    intro a b ⟨ca, hra, hsa⟩ d
    rw [run_add, hra]
    simp [run, hsa]
  rcases Nat.lt_trichotomy s t with h | h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact absurd hrt (key s k ⟨cs, hrs, hss⟩ ct)
  · exact h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact absurd hrs (key t k ⟨ct, hrt, hst⟩ cs)

/-- The busy beaver value, when it exists, is unique. -/
theorem isBB_unique (n v w : Nat) (hv : IsBB n v) (hw : IsBB n w) : v = w := by
  obtain ⟨h, ⟨M, hM⟩, hle⟩ := hv
  obtain ⟨h', ⟨M', hM'⟩, hle'⟩ := hw
  exact Nat.le_antisymm (hle' M v hM) (hle M' w hM')

/-- The best known 1-state machine (`0RA2LA1RA---`, found by opfromthestart): it halts after
3 steps, so BB_DLBA(1, 2) ≥ 3. -/
def champion1 : Machine 1 := Machine.ofTable
  [[some (0, .lend, .R), some (0, .work 1, .L), some (0, .work 0, .R), none]]

/-- `champion1` halts after exactly 3 steps, so BB_DLBA(1, 2) ≥ 3. -/
theorem champion1_halts : HaltsAt champion1 (bbStart 1 (by decide)) 3 :=
  ⟨⟨⟨0, by decide⟩, 2, [0]⟩, by decide +kernel, by decide⟩

/-- The best known 2-state machine (`0RA1RA2RA3LB_---2LA1LB---`, found by opfromthestart): it halts after
19 steps, so BB_DLBA(2, 2) ≥ 19. -/
def champion2 : Machine 2 := Machine.ofTable
  [[some (0, .lend, .R), some (0, .work 0, .R), some (0, .work 1, .R), some (1, .rend, .L)],
   [none, some (0, .work 1, .L), some (1, .work 0, .L), none]]

/-- `champion2` halts after exactly 19 steps, so BB_DLBA(2, 2) ≥ 19. -/
theorem champion2_halts : HaltsAt champion2 (bbStart 2 (by decide)) 19 :=
  ⟨⟨⟨1, by decide⟩, 0, [0, 0]⟩, by decide +kernel, by decide⟩

/-- The best known 3-state machine (`0RA1RA2LB3LB_0RC2RA1LB---_---2LA1RC---`, found by opfromthestart): it halts after
81 steps, so BB_DLBA(3, 2) ≥ 81. -/
def champion3 : Machine 3 := Machine.ofTable
  [[some (0, .lend, .R), some (0, .work 0, .R), some (1, .work 1, .L), some (1, .rend, .L)],
   [some (2, .lend, .R), some (0, .work 1, .R), some (1, .work 0, .L), none],
   [none, some (0, .work 1, .L), some (2, .work 0, .R), none]]

/-- `champion3` halts after exactly 81 steps, so BB_DLBA(3, 2) ≥ 81. -/
theorem champion3_halts : HaltsAt champion3 (bbStart 3 (by decide)) 81 :=
  ⟨⟨⟨2, by decide⟩, 4, [0, 0, 0]⟩, by decide +kernel, by decide⟩

/-- The best known 4-state machine (`---1RA2LD3LB_0RC2RA1LB---_---2LB2RC3LD_---1LD1RC---`, found by opfromthestart): it halts after
267 steps, so BB_DLBA(4, 2) ≥ 267. -/
def champion4 : Machine 4 := Machine.ofTable
  [[none, some (0, .work 0, .R), some (3, .work 1, .L), some (1, .rend, .L)],
   [some (2, .lend, .R), some (0, .work 1, .R), some (1, .work 0, .L), none],
   [none, some (1, .work 1, .L), some (2, .work 1, .R), some (3, .rend, .L)],
   [none, some (3, .work 0, .L), some (2, .work 0, .R), none]]

/-- `champion4` halts after exactly 267 steps, so BB_DLBA(4, 2) ≥ 267. -/
theorem champion4_halts : HaltsAt champion4 (bbStart 4 (by decide)) 267 :=
  ⟨⟨⟨3, by decide⟩, 0, [0, 0, 0, 0]⟩, by decide +kernel, by decide⟩

/-- The best known 5-state machine (`#0RB1LA1LD3LA_---2LA1RB3LC_---2RA1LC---_0RE2RB2LD---_---2RE1RE3LD`, found by opfromthestart): it halts after
831 steps, so BB_DLBA(5, 2) ≥ 831. -/
def champion5 : Machine 5 := Machine.ofTable
  [[some (1, .lend, .R), some (0, .work 0, .L), some (3, .work 0, .L), some (0, .rend, .L)],
   [none, some (0, .work 1, .L), some (1, .work 0, .R), some (2, .rend, .L)],
   [none, some (0, .work 1, .R), some (2, .work 0, .L), none],
   [some (4, .lend, .R), some (1, .work 1, .R), some (3, .work 1, .L), none],
   [none, some (4, .work 1, .R), some (4, .work 0, .R), some (3, .rend, .L)]]

/-- `champion5` halts after exactly 831 steps, so BB_DLBA(5, 2) ≥ 831. -/
theorem champion5_halts : HaltsAt champion5 (bbStart 5 (by decide)) 831 :=
  ⟨⟨⟨2, by decide⟩, 0, [0, 0, 0, 0, 0]⟩, by decide +kernel, by decide⟩

end DLBAParity
