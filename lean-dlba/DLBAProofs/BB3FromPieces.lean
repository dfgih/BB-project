import DLBAParity.Lemmas
/-!
# DP-029 `BB3FromPieces`

The eight first-move pieces and `StateSwap` give `BB_DLBA(3, 2) = 81`.

Lower bound: `champion3_halts` (81 steps).
Upper bound: look at the first entry of the table, state 0 reading the blank first cell.
* If it is undefined, or writes a marker where a work symbol belongs, the machine halts at
  once, after 0 steps.
* If it writes a work symbol and goes to state 0 or 1, one of the eight pieces applies.
* If it goes to state 2, swap the states 1 and 2 (`StateSwap`): the swapped machine has the
  same halting times and its first entry goes to state 1.

The question comes from opfromthestart (https://github.com/gamer6969795/BB-project).
-/
namespace DLBAParity.Solved
open DLBAParity

theorem b3p_read_start : read (bbStart 3 (by decide)) = Cell.work 0 := by decide

/-- If the first step is impossible the machine halts at time 0, so nothing halts later. -/
theorem b3p_stop_at_zero (M : Machine 3) (t : Nat)
    (hstop : step M (bbStart 3 (by decide)) = none)
    (ht : HaltsAt M (bbStart 3 (by decide)) t) : t ≤ 81 := by
  have h0 : HaltsAt M (bbStart 3 (by decide)) 0 := ⟨_, rfl, hstop⟩
  have := haltsAt_unique M _ 0 t h0 ht
  omega

theorem BB3FromPieces : Targets.BB3FromPieces := by
  intro hSwap hA0L hA0R hA1L hA1R hB0L hB0R hB1L hB1R
  -- the eight pieces, indexed by the first move (the state is 0 or 1)
  have piece : ∀ (q : Fin 3) (b : Fin 2) (d : Dir), q ≠ 2 → Targets.BB3From q b d := by
    intro q b d hq
    rcases q with ⟨_ | _ | _ | q, hq3⟩
    · rcases b with ⟨_ | _ | b, hb⟩ <;> cases d
      · exact hA0L
      · exact hA0R
      · exact hA1L
      · exact hA1R
      · omega
      · omega
    · rcases b with ⟨_ | _ | b, hb⟩ <;> cases d
      · exact hB0L
      · exact hB0R
      · exact hB1L
      · exact hB1R
      · omega
      · omega
    · exact absurd rfl hq
    · omega
  refine ⟨by decide, ⟨champion3, champion3_halts⟩, ?_⟩
  intro M t ht
  rcases hfm : M.δ 0 (Cell.work 0) with _ | ⟨q, cell, d⟩
  · -- undefined first entry
    refine b3p_stop_at_zero M t ?_ ht
    unfold step
    rw [b3p_read_start, show (bbStart 3 (by decide)).state = 0 from rfl, hfm]
  · rcases cell with _ | b | _
    · -- writes the left marker: wrong kind of symbol
      refine b3p_stop_at_zero M t ?_ ht
      unfold step
      rw [b3p_read_start, show (bbStart 3 (by decide)).state = 0 from rfl, hfm]
    · by_cases hq : q = 2
      · -- go to state 2: swap states 1 and 2
        subst hq
        have hfm' : (swapState (1 : Fin 3) 2 M).δ 0 (Cell.work 0) = some (1, Cell.work b, d) := by
          simp [swapState, hfm]
        have hiff := hSwap 3 (by decide) M 1 2 t (by decide) (by decide)
        exact piece 1 b d (by decide) (swapState 1 2 M) hfm' t (hiff.mpr ht)
      · exact piece q b d hq M hfm t ht
    · -- writes the right marker: wrong kind of symbol
      refine b3p_stop_at_zero M t ?_ ht
      unfold step
      rw [b3p_read_start, show (bbStart 3 (by decide)).state = 0 from rfl, hfm]

end DLBAParity.Solved
