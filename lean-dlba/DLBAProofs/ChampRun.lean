import DLBAProofs.ChampSeg

/-! # RS (decrement), rounds, count-down, zero round, up-counter, final sweep, the whole run -/
namespace DLBAParity.Champ
open DLBAParity

section run
variable (k : Nat)

/-! ## RS: rightward sweep = binary decrement (most significant bit on cell 1) -/
theorem rs_run : ∀ (n : Nat) (w pre : List (Fin 2)), w.length ≤ n → isZ w = false →
    run (champ k) (rsC w) (⟨stC k, pre.length + 1, pre ++ w⟩ : Config (2*k+5)) =
      some ⟨stA k, pre.length + w.length + 1, pre ++ dec w⟩ := by
  intro n
  induction n with
  | zero =>
    intro w pre hw hz
    cases w with
    | nil => simp [isZ] at hz
    | cons x w => simp at hw
  | succ n ih =>
    intro w pre hw hz
    cases w with
    | nil => simp [isZ] at hz
    | cons x w' =>
      rcases fin2_cases x with rfl | rfl
      · -- C passes a 0
        have hz' : isZ w' = false := by simpa [isZ] using hz
        have e1 := stepR_at' (champ k) (stC k) (stC k) pre w' 0 0 (pre.length + 1) (pre.length + 2)
          _ _ rfl rfl rfl rfl (dC0 k)
        have e2 := ih w' (pre ++ [0]) (by simp at hw; omega) hz'
        have e2' : run (champ k) (rsC w') (⟨stC k, pre.length + 2, pre ++ 0 :: w'⟩ : Config (2*k+5)) =
            some ⟨stA k, pre.length + 1 + w'.length + 1, pre ++ 0 :: dec w'⟩ :=
          run_eq _ e2 rfl (by simp) (by simp) rfl (by simp) (by simp)
        exact run_eq _ (run_chain (champ k) e1 e2' rfl) (by simp [rsC]; omega) rfl rfl rfl
          (by simp <;> omega) (by simp [dec, hz'])
      · cases hz' : isZ w'
        · -- a hop to the next 1
          obtain ⟨j, v, hw', hf⟩ := isZ_false w' hz'
          subst hw'
          have s1 := stepR_at' (champ k) (stC k) (stA k) pre (List.replicate j 0 ++ 1 :: v) 1 0
            (pre.length + 1) (pre.length + 2) _ _ rfl rfl rfl rfl (dC1 k)
          have s2 := sweepR (champ k) (stA k) 0 1 (dA0 k) j (pre ++ [0]) (1 :: v) (pre.length + 2)
            (pre ++ 0 :: (List.replicate j 0 ++ 1 :: v)) (pre ++ 0 :: (List.replicate j 1 ++ 1 :: v))
            (pre.length + j + 2) (by simp) (by simp) (by simp <;> omega) (by simp)
          have s3 := stepL_at' (champ k) (stA k) (stE k) (pre ++ 0 :: List.replicate j 1) v 1 1
            (pre.length + j + 2) (pre.length + j + 1) (pre ++ 0 :: (List.replicate j 1 ++ 1 :: v))
            (pre ++ 0 :: (List.replicate j 1 ++ 1 :: v)) (by simp <;> omega) (by simp) (by simp <;> omega)
            (by simp) (dA1 k)
          have s4 := sweepL (champ k) (stE k) 1 0 (dE1 k) j (pre ++ [0]) (1 :: v) (pre.length + j + 1)
            (pre ++ 0 :: (List.replicate j 1 ++ 1 :: v)) (pre ++ 0 :: (List.replicate j 0 ++ 1 :: v))
            (pre.length + 1) (by simp <;> omega) (by simp) (by simp) (by simp)
          have s5 := stepR_at' (champ k) (stE k) (stC k) pre (List.replicate j 0 ++ 1 :: v) 0 1
            (pre.length + 1) (pre.length + 2) _ _ rfl rfl rfl rfl (dE0 k)
          have s6 := sweepR (champ k) (stC k) 0 0 (dC0 k) j (pre ++ [1]) (1 :: v) (pre.length + 2)
            (pre ++ 1 :: (List.replicate j 0 ++ 1 :: v)) (pre ++ 1 :: (List.replicate j 0 ++ 1 :: v))
            (pre.length + j + 2) (by simp) (by simp) (by simp <;> omega) (by simp)
          have s7 := ih (1 :: v) (pre ++ 1 :: List.replicate j 0) (by simp at hw ⊢; omega) (by simp [isZ])
          have s7' : run (champ k) (rsC (1 :: v)) (⟨stC k, pre.length + j + 2, pre ++ 1 :: (List.replicate j 0 ++ 1 :: v)⟩ : Config (2*k+5)) =
              some ⟨stA k, pre.length + j + 1 + (v.length + 1) + 1, pre ++ 1 :: (List.replicate j 0 ++ dec (1 :: v))⟩ :=
            run_eq _ s7 rfl (by simp <;> omega) (by simp) rfl (by simp <;> omega) (by simp)
          have e := run_chain (champ k) s1 (run_chain (champ k) s2 (run_chain (champ k) s3
            (run_chain (champ k) s4 (run_chain (champ k) s5 (run_chain (champ k) s6 s7' rfl) rfl) rfl) rfl) rfl) rfl
          have hz2 : isZ (List.replicate j 0 ++ 1 :: v) = false := by simp [isZ_rep_app, isZ]
          refine run_eq _ e ?_ rfl rfl rfl (by simp <;> omega) ?_
          · simp only [rsC, hz2, hf, rsC_rep_app]; simp; omega
          · simp [dec, hz2, dec_rep_app j (1 :: v) (by simp [isZ])]
        · -- the last 1: decrement
          have hw' := isZ_true w' hz'
          generalize hm : w'.length = m at hw'
          subst hw'
          have s1 := stepR_at' (champ k) (stC k) (stA k) pre (List.replicate m 0) 1 0
            (pre.length + 1) (pre.length + 2) _ _ rfl rfl rfl rfl (dC1 k)
          have s2 := sweepR (champ k) (stA k) 0 1 (dA0 k) m (pre ++ [0]) [] (pre.length + 2)
            (pre ++ 0 :: List.replicate m 0) (pre ++ 0 :: List.replicate m 1)
            (pre.length + m + 2) (by simp) (by simp) (by simp <;> omega) (by simp)
          refine run_eq _ (run_chain (champ k) s1 s2 rfl) ?_ rfl rfl rfl (by simp <;> omega) ?_
          · simp [rsC, isZ_rep]; omega
          · simp [dec, isZ_rep]

/-! ## One round of the count-down -/
def roundC (L : Nat) (w : List (Fin 2)) : Nat := 1 + lsCost w + blk k L + rsC w

theorem round_run (L : Nat) (w : List (Fin 2)) (hL : w.length = L) (hz : isZ w = false) :
    run (champ k) (roundC k L w) (⟨stA k, L + 1, w⟩ : Config (2*k+5)) =
      some ⟨stA k, L + 1, dec w⟩ := by
  subst hL
  have r1 := stepRend' (champ k) (stA k) (stD k) w (w.length + 1) w.length rfl rfl (dAr k)
  have r2 := ls_full k w
  have r3 := block k w
  have r4 := rs_run k w.length w [] (Nat.le_refl _) hz
  have r4' : run (champ k) (rsC w) (⟨stC k, 1, w⟩ : Config (2*k+5)) =
      some ⟨stA k, w.length + 1, dec w⟩ := run_eq _ r4 rfl (by simp) (by simp) rfl (by simp) (by simp)
  exact run_chain (champ k) r1 (run_chain (champ k) r2 (run_chain (champ k) r3 r4' rfl) rfl)
    (by simp [roundC]; omega)

/-- The last round, on the zero word: on to the up-counter. -/
theorem zero_round (L : Nat) :
    run (champ k) (1 + L + blk k L + L + 1) (⟨stA k, L + 1, List.replicate L 0⟩ : Config (2*k+5)) =
      some ⟨stE k, L, List.replicate L 0⟩ := by
  have r1 := stepRend' (champ k) (stA k) (stD k) (List.replicate L 0) (L + 1) L (by simp) (by simp) (dAr k)
  have r2 := ls_full k (List.replicate L 0)
  rw [lsCost_rep, List.length_replicate] at r2
  have r3 := block k (List.replicate L 0)
  rw [List.length_replicate] at r3
  have r4 := sweepR (champ k) (stC k) 0 0 (dC0 k) L [] [] 1 (List.replicate L 0) (List.replicate L 0)
    (L + 1) (by simp) (by simp) (by simp) (by simp)
  have r5 := stepRend' (champ k) (stC k) (stE k) (List.replicate L 0) (L + 1) L (by simp) (by simp) (dCr k)
  exact run_chain (champ k) r1 (run_chain (champ k) r2 (run_chain (champ k) r3
    (run_chain (champ k) r4 r5 rfl) rfl) rfl) (by omega)

/-! ## The count-down from all ones to all zeros (most significant bit split) -/
def DC (L : Nat) : List (Fin 2) → Nat → Nat
  | _, 0 => 0
  | pre, m + 1 => DC L (pre ++ [1]) m + roundC k L (pre ++ 1 :: List.replicate m 0) + DC L (pre ++ [0]) m

theorem down (L : Nat) : ∀ (m : Nat) (pre : List (Fin 2)), pre.length + m = L →
    run (champ k) (DC k L pre m) (⟨stA k, L + 1, pre ++ List.replicate m 1⟩ : Config (2*k+5)) =
      some ⟨stA k, L + 1, pre ++ List.replicate m 0⟩ := by
  intro m
  induction m with
  | zero => intro pre _; simp [DC, run]
  | succ m ih =>
    intro pre hL
    have e1 := ih (pre ++ [1]) (by simp <;> omega)
    have e1' : run (champ k) (DC k L (pre ++ [1]) m) (⟨stA k, L + 1, pre ++ List.replicate (m+1) 1⟩ : Config (2*k+5)) =
        some ⟨stA k, L + 1, pre ++ 1 :: List.replicate m 0⟩ :=
      run_eq _ e1 rfl rfl (by simp [List.replicate_succ]) rfl rfl (by simp)
    have e2 := round_run k L (pre ++ 1 :: List.replicate m 0) (by simp <;> omega)
      (isZ_app pre _ (by simp [isZ]))
    rw [dec_app pre _ (by simp [isZ])] at e2
    have e2' : run (champ k) (roundC k L (pre ++ 1 :: List.replicate m 0)) (⟨stA k, L + 1, pre ++ 1 :: List.replicate m 0⟩ : Config (2*k+5)) =
        some ⟨stA k, L + 1, pre ++ 0 :: List.replicate m 1⟩ :=
      run_eq _ e2 rfl rfl rfl rfl rfl (by simp [dec, isZ_rep])
    have e3 := ih (pre ++ [0]) (by simp <;> omega)
    have e3' : run (champ k) (DC k L (pre ++ [0]) m) (⟨stA k, L + 1, pre ++ 0 :: List.replicate m 1⟩ : Config (2*k+5)) =
        some ⟨stA k, L + 1, pre ++ List.replicate (m+1) 0⟩ :=
      run_eq _ e3 rfl rfl (by simp) rfl rfl (by simp [List.replicate_succ])
    exact run_chain (champ k) e1' (run_chain (champ k) e2' e3' rfl) (by simp only [DC]; omega)

/-! ## The up-counter (least significant bit on cell L) -/
def uC : Nat → Nat
  | 0 => 0
  | m + 1 => 2 * uC m + 2 * m + 2

theorem up : ∀ (m : Nat) (pre : List (Fin 2)),
    run (champ k) (uC m) (⟨stE k, pre.length + m, pre ++ List.replicate m 0⟩ : Config (2*k+5)) =
      some ⟨stE k, pre.length + m, pre ++ List.replicate m 1⟩ := by
  intro m
  induction m with
  | zero => intro pre; simp [uC, run]
  | succ m ih =>
    intro pre
    have e1 := ih (pre ++ [0])
    have e1' : run (champ k) (uC m) (⟨stE k, pre.length + (m + 1), pre ++ List.replicate (m+1) 0⟩ : Config (2*k+5)) =
        some ⟨stE k, pre.length + 1 + m, pre ++ 0 :: List.replicate m 1⟩ :=
      run_eq _ e1 rfl (by simp <;> omega) (by simp [List.replicate_succ]) rfl (by simp) (by simp)
    have e2 := sweepL (champ k) (stE k) 1 0 (dE1 k) m (pre ++ [0]) [] (pre.length + 1 + m)
      (pre ++ 0 :: List.replicate m 1) (pre ++ 0 :: List.replicate m 0) (pre.length + 1)
      (by simp) (by simp) (by simp) (by simp)
    have e3 := stepR_at' (champ k) (stE k) (stC k) pre (List.replicate m 0) 0 1
      (pre.length + 1) (pre.length + 2) _ _ rfl rfl rfl rfl (dE0 k)
    have e4 := sweepR (champ k) (stC k) 0 0 (dC0 k) m (pre ++ [1]) [] (pre.length + 2)
      (pre ++ 1 :: List.replicate m 0) (pre ++ 1 :: List.replicate m 0) (pre.length + m + 2)
      (by simp) (by simp) (by simp <;> omega) (by simp)
    have e5 := stepRend' (champ k) (stC k) (stE k) (pre ++ 1 :: List.replicate m 0)
      (pre.length + m + 2) (pre.length + (m + 1)) (by simp <;> omega) (by simp <;> omega) (dCr k)
    have e6 := ih (pre ++ [1])
    have e6' : run (champ k) (uC m) (⟨stE k, pre.length + (m + 1), pre ++ 1 :: List.replicate m 0⟩ : Config (2*k+5)) =
        some ⟨stE k, pre.length + (m + 1), pre ++ List.replicate (m+1) 1⟩ :=
      run_eq _ e6 rfl (by simp <;> omega) (by simp) rfl (by simp <;> omega) (by simp [List.replicate_succ])
    exact run_chain (champ k) e1' (run_chain (champ k) e2 (run_chain (champ k) e3
      (run_chain (champ k) e4 (run_chain (champ k) e5 e6' rfl) rfl) rfl) rfl) (by simp only [uC]; omega)

/-- The final sweep: E clears the ones, bounces into B, B walks to the right marker. -/
theorem final (L : Nat) :
    run (champ k) (L + 1 + L) (⟨stE k, L, List.replicate L 1⟩ : Config (2*k+5)) =
      some ⟨stB k, L + 1, List.replicate L 0⟩ := by
  have e1 := sweepL (champ k) (stE k) 1 0 (dE1 k) L [] [] L (List.replicate L 1)
    (List.replicate L 0) 0 (by simp) (by simp) (by simp) (by simp)
  have e2 := run_one (champ k) _ _ (step_lendR (champ k) (stE k) (stB k) (List.replicate L 0) (dEl k))
  have e3 := sweepR (champ k) (stB k) 0 0 (dB0 k) L [] [] 1 (List.replicate L 0)
    (List.replicate L 0) (L + 1) (by simp) (by simp) (by simp) (by simp)
  exact run_chain (champ k) e1 (run_chain (champ k) e2 e3 rfl) (by omega)

/-! ## The whole run -/
/-- The step count, as a sum of the segments. -/
def T (L : Nat) : Nat := L + DC k L [] L + (1 + L + blk k L + L + 1) + uC L + (L + 1 + L)

theorem bbStartL_eq (L : Nat) :
    bbStartL (2*k+5) L (by omega) = (⟨stA k, 1, List.replicate L 0⟩ : Config (2*k+5)) := rfl

theorem champ_run (L : Nat) :
    run (champ k) (T k L) (bbStartL (2*k+5) L (by omega)) =
      some ⟨stB k, L + 1, List.replicate L 0⟩ := by
  rw [bbStartL_eq]
  have p1 := sweepR (champ k) (stA k) 0 1 (dA0 k) L [] [] 1 (List.replicate L 0)
    (List.replicate L 1) (L + 1) (by simp) (by simp) (by simp) (by simp)
  have p2 := down k L L [] (by simp)
  simp only [List.nil_append] at p2
  have p3 := zero_round k L
  have p4 := up k L []
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at p4
  have p5 := final k L
  exact run_chain (champ k) p1 (run_chain (champ k) p2 (run_chain (champ k) p3
    (run_chain (champ k) p4 p5 rfl) rfl) rfl) (by simp only [T]; omega)

theorem champ_haltsT (L : Nat) : HaltsAt (champ k) (bbStartL (2*k+5) L (by omega)) (T k L) :=
  ⟨_, champ_run k L, by
    have := step_rend_none (champ k) (stB k) (List.replicate L 0) (dBr k)
    simpa using this⟩
end run

end DLBAParity.Champ
