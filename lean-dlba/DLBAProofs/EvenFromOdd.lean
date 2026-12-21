import Mathlib
import DLBAParity.Lemmas
/-!
# DP-015 `EvenFromOdd`

Bridge: closure under negation turns the odd decider into the even one. Each
`n ≥ 1` has exactly one busy beaver value (`isBB_unique`), so `BBOdd n ↔ ¬ BBEven n`
and negation-closure of halting-decidability turns the odd decider into an even one.
-/

namespace DLBAParity.Solved

theorem EvenFromOdd : DLBAParity.Targets.EvenFromOdd := by
  intro hNeg hExists hOddDecider
  -- The negated decider: same machine, halts exactly when `¬ BBOdd n`.
  obtain ⟨q, hq, M, hM⟩ :=
    hNeg DLBAParity.BBOdd hOddDecider
  refine ⟨q, hq, M, ?_⟩
  intro n hn
  rw [hM n hn]
  -- For n ≥ 1, `¬ BBOdd n ↔ BBEven n` by uniqueness of the BB value.
  constructor
  · intro hNotOdd
    obtain ⟨v, hv⟩ := hExists n hn
    refine ⟨v, hv, ?_⟩
    by_contra hne
    apply hNotOdd
    have hmod : v % 2 = 1 := by omega
    exact ⟨v, hv, hmod⟩
  · rintro ⟨v, hv, hmodv⟩ ⟨w, hw, hmodw⟩
    have hvw : v = w := DLBAParity.isBB_unique n v w hv hw
    omega

end DLBAParity.Solved
