import Mathlib
import DLBAParity.Lemmas
/-!
# DP-003 `BBExistsFromBound`

Bridge: the step bound (`HaltBound`) gives `BBExists`. The machine that halts
immediately (every transition undefined) shows 0 is a halting time; the bound
`B = n * (n + 2) * 2 ^ n` caps all halting times, so the greatest halting time
`≤ B` (via `Nat.findGreatest`) is a halting time bounding every halting time.

Based on the BBChallenge community decomposition
(https://gamer6969795.github.io/BB-project/).
-/

namespace DLBAParity.Solved

theorem BBExistsFromBound : DLBAParity.Targets.BBExistsFromBound := by
  classical
  intro hBound n hn
  have hn' : 0 < n := hn
  -- The machine that halts at once.
  let M0 : DLBAParity.Machine n := ⟨fun _ _ => none⟩
  have h0 : DLBAParity.HaltsAt M0 (DLBAParity.bbStart n hn') 0 := by
    refine ⟨DLBAParity.bbStart n hn', rfl, ?_⟩
    simp [M0, DLBAParity.step]
  -- The predicate: t is the halting time of some n-state machine from the BB start.
  let P : Nat → Prop := fun t =>
    ∃ M : DLBAParity.Machine n, DLBAParity.HaltsAt M (DLBAParity.bbStart n hn') t
  have hP0 : P 0 := ⟨M0, h0⟩
  set B : Nat := n * (n + 2) * 2 ^ n with hB
  have hB0 : 0 ≤ B := Nat.zero_le _
  -- v = greatest halting time ≤ B.
  set v : Nat := Nat.findGreatest P B with hv
  have hvP : P v := Nat.findGreatest_spec hB0 hP0
  obtain ⟨Mv, hMv⟩ := hvP
  refine ⟨v, hn', ⟨Mv, hMv⟩, ?_⟩
  intro M t ht
  have htB : t < B := hBound n hn' M t ht
  have htP : P t := ⟨M, ht⟩
  -- t ≤ B and P t, so t ≤ greatest such = v.
  have hle : t ≤ v := Nat.le_findGreatest (Nat.le_of_lt htB) htP
  exact hle

end DLBAParity.Solved
