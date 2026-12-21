import DLBAProofs.ChampDecMain
import DLBAProofs.ChampDecW0H

/-!
# DP-036 / DP-031 from the truth set of `ChampAlpha` (the machine side)

`dm g` decides every two-number predicate `f` that is "`n` even, `n ≥ 4`, `α = n`" on the rows
`n ≥ 4` and has `α ≤ 3` on the rows `1 ≤ n ≤ 3` (lookup table `g`, chosen classically, so no case
split on the open rows is needed). The truth-set theorem itself is a HYPOTHESIS here.
-/
namespace DLBAParity.Dec

/-- The general reduction, Work0 form. -/
theorem work0_of_shape (f : Nat → Nat → Prop)
    (H1 : ∀ n α, 4 ≤ n → (f n α ↔ n % 2 = 0 ∧ α = n))
    (H2 : ∀ n α, 1 ≤ n → n ≤ 3 → f n α → α ≤ 3) : Work0DecidesPair f := by
  let g : Nat → Nat → Bool := fun n k => @decide (f n k) (Classical.propDecidable _)
  have key : ∀ n k, 1 ≤ n → (ans g n k = true ↔ f n k) := by
    intro n k hn
    by_cases hs : n ≤ 3
    · simp only [ans, hs, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, g]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨H2 n k hn hs h, h⟩
    · simp only [ans, hs, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      rw [H1 n k (by omega)]
      constructor
      · intro h; exact ⟨h.1, h.2.symm⟩
      · intro h; exact ⟨h.1, h.2.symm⟩
  refine ⟨29, by decide, dm g, fun n k hn => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · have e : ans g n k = true := (key n k hn).mpr hf
    have := dm_spec g n k hn
    rw [e] at this; exact this
  · have e : ans g n k = false := by
      cases h : ans g n k
      · rfl
      · exact absurd ((key n k hn).mp h) hf
    have := dm_spec g n k hn
    rw [e] at this; exact this

/-- The general reduction, halting form (through the wrapper `DecW0H.wrap`, 31 states). -/
theorem halt_of_shape (f : Nat → Nat → Prop)
    (H1 : ∀ n α, 4 ≤ n → (f n α ↔ n % 2 = 0 ∧ α = n))
    (H2 : ∀ n α, 1 ≤ n → n ≤ 3 → f n α → α ≤ 3) : HaltDecidesPair f :=
  DecW0H.work0Pair_to_haltPair f (work0_of_shape f H1 H2)

/-- DP-036 from the two facts about `ChampAlpha` it needs. -/
theorem dp036_of (H1 : ∀ n α, 4 ≤ n → (ChampAlpha n α ↔ n % 2 = 0 ∧ α = n))
    (H2 : ∀ n α, 1 ≤ n → n ≤ 3 → ChampAlpha n α → α ≤ 3) : Targets.ChampAlphaWork0Decider :=
  work0_of_shape ChampAlpha H1 H2

/-- DP-031 from the same two facts. -/
theorem dp031_of (H1 : ∀ n α, 4 ≤ n → (ChampAlpha n α ↔ n % 2 = 0 ∧ α = n))
    (H2 : ∀ n α, 1 ≤ n → n ≤ 3 → ChampAlpha n α → α ≤ 3) : Targets.ChampAlphaDecider :=
  halt_of_shape ChampAlpha H1 H2

/-- The truth-set statement of the paper (champ/REPORT.md §8), with the open rows as parameters. -/
def TruthSet (c₂ : Option (Fin 3)) (c₃ : Bool) : Prop :=
  ∀ n α, ChampAlpha n α ↔
    (n % 2 = 0 ∧ 4 ≤ n ∧ α = n) ∨ (n = 2 ∧ c₂.map Fin.val = some α) ∨ (n = 3 ∧ α = 2 ∧ c₃ = true)

theorem H1_of_truth {c₂ : Option (Fin 3)} {c₃ : Bool} (hZ : TruthSet c₂ c₃) :
    ∀ n α, 4 ≤ n → (ChampAlpha n α ↔ n % 2 = 0 ∧ α = n) := by
  intro n α hn
  rw [hZ n α]
  constructor
  · rintro (⟨h1, _, h3⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact ⟨h1, h3⟩
    · omega
    · omega
  · rintro ⟨h1, h2⟩; exact Or.inl ⟨h1, hn, h2⟩

theorem H2_of_truth {c₂ : Option (Fin 3)} {c₃ : Bool} (hZ : TruthSet c₂ c₃) :
    ∀ n α, 1 ≤ n → n ≤ 3 → ChampAlpha n α → α ≤ 3 := by
  intro n α _ hn h
  rcases (hZ n α).mp h with ⟨_, h2, _⟩ | ⟨_, hc⟩ | ⟨_, h2, _⟩
  · omega
  · cases c₂ with
    | none => simp at hc
    | some x =>
      simp at hc
      have := x.isLt
      omega
  · omega

/-- **DP-036 from the truth set** (any of the 8 cases). -/
theorem dp036_of_truth (c₂ : Option (Fin 3)) (c₃ : Bool) (hZ : TruthSet c₂ c₃) :
    Targets.ChampAlphaWork0Decider :=
  dp036_of (H1_of_truth hZ) (H2_of_truth hZ)

/-- **DP-031 from the truth set** (any of the 8 cases). -/
theorem dp031_of_truth (c₂ : Option (Fin 3)) (c₃ : Bool) (hZ : TruthSet c₂ c₃) :
    Targets.ChampAlphaDecider :=
  dp031_of (H1_of_truth hZ) (H2_of_truth hZ)

end DLBAParity.Dec
