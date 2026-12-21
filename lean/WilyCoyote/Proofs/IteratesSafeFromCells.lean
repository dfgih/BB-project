import WilyCoyote.Proofs.CellsCommon
/-!
# WC-145 `IteratesSafeFromCells`

Bridge: `CellsTickCorrect → CellsSafe → IteratesSafe`.

Strong induction on the iterate. If no earlier iterate is dangerous, `cellIter` agrees with
`tickIter` up to `n` (by `CellsTickCorrect`). If `tickIter n` were dangerous, the scan would
cross the whole word alive (`arrive_end`) and reach the first blank cell, index
`k = (tickIter n).length ≥ 3`, in state 2. In every earlier tick `m` that cell received no
signal, because a tick on a safe word sends nothing past the end of the new word
(`tick_facts`) and words never shrink (`cellIter_mono`). That contradicts `CellsSafe`.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open WilyCoyote Sym Cells

/-- If the danger automaton ends in state 2 on a word without 0s, the cell after the word
receives `arrive 2`. -/
theorem arrive_end : ∀ (rest : List Sym) (a : Nat) (y : Sym) (r : List Sym), y ≠ s0 →
    (∀ z ∈ rest, z ≠ s0) → rest.foldl dangerStep (dangerStep a y) = 2 →
    (runCells (.arrive a) (y :: (rest ++ s0 :: r))).2.getD (rest.length + 1) .none =
      .arrive 2
  | [], a, y, r, hy, _, h => by
    simp only [List.foldl_nil] at h
    rw [runCells_cons, cellStep_live a hy 2 h (by omega), List.nil_append, runCells_cons]
    rfl
  | x :: t, a, y, r, hy, hz, h => by
    simp only [List.foldl_cons] at h
    have hd : dangerStep a y ≤ 2 := by
      refine Nat.le_of_not_lt fun hd => ?_
      have := foldl_dead t (dangerStep (dangerStep a y) x)
        (by rw [dangerStep_dead _ x (by omega)]; exact Nat.le_refl 3)
      omega
    rw [runCells_cons, cellStep_live a hy _ rfl hd]
    simp only [List.cons_append, List.length_cons, gcs]
    exact arrive_end t _ x r (hz x (by simp)) (fun z hzt => hz z (by simp [hzt])) h

theorem IteratesSafeFromCells : Targets.IteratesSafeFromCells := by
  intro h141 h144
  -- cellIter = tickIter as long as no earlier iterate is dangerous
  have heq : ∀ N, (∀ m, m < N → ¬ Dangerous (tickIter m)) → ∀ m, m ≤ N →
      cellIter m = tickIter m := by
    intro N hN m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have e := ih (by omega)
      show cellsTick (cellIter m) = tickWord (tickIter m)
      rw [e]
      exact h141 _ (e ▸ (cellIter_good m).1.1) (hN m (by omega))
  have main : ∀ N, (∀ m, m < N → ¬ Dangerous (tickIter m)) → ¬ Dangerous (tickIter N) := by
    intro N hN hD
    have eN := heq N hN N (Nat.le_refl N)
    obtain ⟨⟨hz, hne⟩, hl⟩ := cellIter_good N
    rw [← eN] at hD
    obtain ⟨y, rest, hw⟩ : ∃ y rest, cellIter N = y :: rest := by
      cases h : cellIter N with
      | nil => exact absurd h hne
      | cons y rest => exact ⟨y, rest, rfl⟩
    rw [hw] at hz hl hD
    -- the first blank cell
    have hk : 3 ≤ rest.length + 1 := by simpa using hl
    apply h144 (rest.length + 1) N hk
    · -- earlier ticks sent it nothing
      intro m hm
      have em := heq N hN m (by omega)
      obtain ⟨X, q, _, _, _, h4, h5⟩ := tick_facts (cellIter m) (cellIter_good m).1
      obtain ⟨_, h6⟩ := h5 (em ▸ hN m hm)
      apply h6
      have hmono := cellIter_mono (show m + 1 ≤ N by omega)
      have : (cellIter (m + 1)).length = X.length := by
        show (cellsTick (cellIter m)).length = _
        rw [h4, cStep_length]
      rw [hw] at hmono
      simp only [List.length_cons] at hmono
      omega
    · -- this tick it receives `arrive 2`
      show (runCells (.arrive 0) (padded (cellIter N))).2.getD (rest.length + 1) .none = _
      rw [hw]
      exact arrive_end rest 0 y [s0, s0, s0] (hz y (by simp))
        (fun z hzr => hz z (by simp [hzr])) hD
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih => exact main n ih
