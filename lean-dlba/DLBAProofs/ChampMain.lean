import DLBAProofs.ChampRun

/-! # The step count in closed form: sums over all words of length L -/
namespace DLBAParity.Champ
open DLBAParity

/-- Sum of `f` over all words of length `m` (cell 1 first). -/
def sumW (f : List (Fin 2) → Nat) : Nat → Nat
  | 0 => f []
  | m + 1 => sumW (fun w => f (0 :: w)) m + sumW (fun w => f (1 :: w)) m

theorem sumW_congr : ∀ (m : Nat) (f g : List (Fin 2) → Nat),
    (∀ w, w.length = m → f w = g w) → sumW f m = sumW g m := by
  intro m
  induction m with
  | zero => intro f g h; exact h [] rfl
  | succ m ih =>
    intro f g h
    simp only [sumW]
    rw [ih (fun w => f (0 :: w)) (fun w => g (0 :: w)) (fun w hw => h _ (by simp [hw])),
      ih (fun w => f (1 :: w)) (fun w => g (1 :: w)) (fun w hw => h _ (by simp [hw]))]

theorem sumW_add : ∀ (m : Nat) (f g : List (Fin 2) → Nat),
    sumW (fun w => f w + g w) m = sumW f m + sumW g m := by
  intro m
  induction m with
  | zero => intro f g; rfl
  | succ m ih =>
    intro f g
    simp only [sumW]
    rw [ih (fun w => f (0 :: w)) (fun w => g (0 :: w)), ih (fun w => f (1 :: w)) (fun w => g (1 :: w))]
    omega

theorem sumW_const (c : Nat) : ∀ m : Nat, sumW (fun _ => c) m = c * 2 ^ m := by
  intro m
  induction m with
  | zero => simp [sumW]
  | succ m ih => simp only [sumW, ih, Nat.pow_succ]; grind

theorem sumW_mul (c : Nat) : ∀ (m : Nat) (f : List (Fin 2) → Nat),
    sumW (fun w => c * f w) m = c * sumW f m := by
  intro m
  induction m with
  | zero => intro f; rfl
  | succ m ih =>
    intro f
    simp only [sumW]
    rw [ih (fun w => f (0 :: w)), ih (fun w => f (1 :: w)), Nat.mul_add]

theorem sumW_isZ (c : Nat) : ∀ m : Nat, sumW (fun w => if isZ w then c else 0) m = c := by
  intro m
  induction m with
  | zero => simp [sumW, isZ]
  | succ m ih =>
    simp only [sumW]
    have h0 : sumW (fun w => if isZ ((0 : Fin 2) :: w) then c else 0) m = c := by
      have e : sumW (fun w => if isZ ((0 : Fin 2) :: w) then c else 0) m =
          sumW (fun w => if isZ w then c else 0) m := sumW_congr m _ _ (fun w _ => by simp [isZ])
      rw [e, ih]
    have h1 : sumW (fun w => if isZ ((1 : Fin 2) :: w) then c else 0) m = 0 := by
      rw [sumW_congr m _ (fun _ => 0) (fun w _ => by simp [isZ]), sumW_const]; simp
    rw [h0, h1]; rfl

/-! ## The count-down is the sum of the rounds over all words -/
theorem DC_sum (k L : Nat) : ∀ (m : Nat) (pre : List (Fin 2)),
    DC k L pre m + roundC k L (pre ++ List.replicate m 0) = sumW (fun w => roundC k L (pre ++ w)) m := by
  intro m
  induction m with
  | zero => intro pre; simp [DC, sumW]
  | succ m ih =>
    intro pre
    simp only [DC, sumW]
    have h1 := ih (pre ++ [1])
    have h0 := ih (pre ++ [0])
    have e1 : sumW (fun w => roundC k L (pre ++ [1] ++ w)) m = sumW (fun w => roundC k L (pre ++ 1 :: w)) m :=
      sumW_congr m _ _ (fun w _ => by simp)
    have e0 : sumW (fun w => roundC k L (pre ++ [0] ++ w)) m = sumW (fun w => roundC k L (pre ++ 0 :: w)) m :=
      sumW_congr m _ _ (fun w _ => by simp)
    have r1 : roundC k L (pre ++ [1] ++ List.replicate m 0) = roundC k L (pre ++ 1 :: List.replicate m 0) := by simp
    have r0 : roundC k L (pre ++ [0] ++ List.replicate m 0) = roundC k L (pre ++ List.replicate (m+1) 0) := by
      simp [List.replicate_succ]
    omega

/-! ## Partial sums and their recurrences -/
def SB (m : Nat) : Nat := sumW (fun w => if lsS w then 1 else 0) m
def SC (m : Nat) : Nat := sumW lsC m
def SF (m : Nat) : Nat := sumW fz m
def SR (m : Nat) : Nat := sumW rsC m

theorem SB_rec (m : Nat) : SB (m + 1) + SB m = 2 ^ m := by
  unfold SB
  simp only [sumW]
  have h0 : sumW (fun w => if lsS ((0 : Fin 2) :: w) then 1 else 0) m = 0 := by
    rw [sumW_congr m _ (fun _ => 0) (fun w _ => by simp [lsS]), sumW_const]; simp
  have h1 : sumW (fun w => if lsS ((1 : Fin 2) :: w) then 1 else 0) m + sumW (fun w => if lsS w then 1 else 0) m
      = 2 ^ m := by
    rw [← sumW_add, sumW_congr m _ (fun _ => 1) (fun w _ => by cases h : lsS w <;> simp [lsS, h]), sumW_const]
    simp
  omega

theorem SC_rec (m : Nat) : SC (m + 1) = 2 * SC m + 2 * 2 ^ m + 2 * SB m := by
  unfold SC SB
  simp only [sumW]
  have h0 : sumW (fun w => lsC ((0 : Fin 2) :: w)) m =
      sumW lsC m + 2 ^ m + 2 * sumW (fun w => if lsS w then 1 else 0) m := by
    rw [sumW_congr m _ (fun w => (lsC w + 1) + 2 * (if lsS w then 1 else 0))
      (fun w _ => by cases h : lsS w <;> simp [lsC, h] <;> omega)]
    rw [sumW_add, sumW_add, sumW_const, sumW_mul]; omega
  have h1 : sumW (fun w => lsC ((1 : Fin 2) :: w)) m = sumW lsC m + 2 ^ m := by
    rw [sumW_congr m _ (fun w => lsC w + 1) (fun w _ => by simp [lsC])]
    rw [sumW_add, sumW_const]; omega
  omega

theorem SF_rec (m : Nat) : SF (m + 1) = SF m + 2 ^ m := by
  unfold SF
  simp only [sumW]
  have h0 : sumW (fun w => fz ((0 : Fin 2) :: w)) m = sumW fz m + 2 ^ m := by
    rw [sumW_congr m _ (fun w => fz w + 1) (fun w _ => by simp [fz])]
    rw [sumW_add, sumW_const]; omega
  have h1 : sumW (fun w => fz ((1 : Fin 2) :: w)) m = 0 := by
    rw [sumW_congr m _ (fun _ => 0) (fun w _ => by simp [fz]), sumW_const]; simp
  omega

theorem fz_rep (m : Nat) : fz (List.replicate m 0) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, fz, ih]

theorem rsC_rep (m : Nat) : rsC (List.replicate m 0) = m := by
  have := rsC_rep_app m []
  simpa [rsC] using this

theorem SR_rec (m : Nat) : SR (m + 1) + (2 * m + 2) = 2 * SR m + 2 * SF m + 4 * 2 ^ m := by
  unfold SR SF
  simp only [sumW]
  have h0 : sumW (fun w => rsC ((0 : Fin 2) :: w)) m = sumW rsC m + 2 ^ m := by
    rw [sumW_congr m _ (fun w => rsC w + 1) (fun w _ => by simp [rsC])]
    rw [sumW_add, sumW_const]; omega
  have h1 : sumW (fun w => rsC ((1 : Fin 2) :: w)) m + (2 * m + 2) =
      sumW rsC m + 2 * sumW fz m + 3 * 2 ^ m := by
    have hz := sumW_isZ (2 * m + 2) m
    rw [← hz, ← sumW_add]
    rw [sumW_congr m _ (fun w => (rsC w + 2 * fz w) + 3) ?_]
    · rw [sumW_add, sumW_add, sumW_mul, sumW_const] <;> omega
    · intro w hw
      cases hz' : isZ w
      · simp [rsC, hz'] <;> omega
      · have hw' := isZ_true w hz'
        rw [hw] at hw'
        rw [hw']
        simp [rsC, isZ_rep, fz_rep, rsC_rep]
        omega
  omega

/-! ## Closed forms -/
theorem SB_closed : ∀ m : Nat,
    3 * SB m + (if m % 2 = 0 then 1 else 0) = 2 ^ m + (if m % 2 = 0 then 0 else 1) := by
  intro m
  induction m with
  | zero => simp [SB, sumW, lsS]
  | succ m ih =>
    have h := SB_rec m
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    rw [hp]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · have hm' : (m + 1) % 2 = 1 := by omega
      simp only [hm, hm'] at ih ⊢; simp at ih ⊢; omega
    · have hm' : (m + 1) % 2 = 0 := by omega
      simp only [hm, hm'] at ih ⊢; simp at ih ⊢; omega

theorem pow_succ_mul (m : Nat) : (m + 1) * 2 ^ (m + 1) = 2 * (m * 2 ^ m) + 2 * 2 ^ m := by
  rw [Nat.pow_succ, Nat.add_mul, Nat.one_mul]
  rw [← Nat.mul_assoc, Nat.mul_comm (m * 2 ^ m) 2, Nat.mul_comm (2 ^ m) 2]

theorem SC_closed : ∀ m : Nat,
    9 * SC m + 2 * 2 ^ m + (if m % 2 = 0 then 0 else 2) = 12 * (m * 2 ^ m) + (if m % 2 = 0 then 2 else 0) := by
  intro m
  induction m with
  | zero => simp [SC, sumW, lsC]
  | succ m ih =>
    have h := SC_rec m
    have hb := SB_closed m
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    have hq := pow_succ_mul m
    rw [hq, hp]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · have hm' : (m + 1) % 2 = 1 := by omega
      simp only [hm, hm'] at ih hb ⊢; simp at ih hb ⊢; omega
    · have hm' : (m + 1) % 2 = 0 := by omega
      simp only [hm, hm'] at ih hb ⊢; simp at ih hb ⊢; omega

theorem SF_closed : ∀ m : Nat, SF m + 1 = 2 ^ m := by
  intro m
  induction m with
  | zero => simp [SF, sumW, fz]
  | succ m ih => have := SF_rec m; rw [Nat.pow_succ]; omega

theorem SR_closed : ∀ m : Nat, SR m + 6 * 2 ^ m = 3 * (m * 2 ^ m) + 2 * m + 6 := by
  intro m
  induction m with
  | zero => simp [SR, sumW, rsC]
  | succ m ih =>
    have h := SR_rec m
    have hf := SF_closed m
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    have hq := pow_succ_mul m
    rw [hq, hp]
    omega

theorem uC_closed : ∀ m : Nat, uC m + 2 * m + 4 = 4 * 2 ^ m := by
  intro m
  induction m with
  | zero => simp [uC]
  | succ m ih => simp only [uC, Nat.pow_succ]; omega

theorem sum_round (k L : Nat) :
    sumW (roundC k L) L = (1 + blk k L) * 2 ^ L + SC L + 4 * SB L + SR L := by
  unfold roundC lsCost SC SB SR
  rw [sumW_congr L _ (fun w => ((1 + blk k L) + lsC w) + 4 * (if lsS w then 1 else 0) + rsC w)
    (fun w _ => by cases lsS w <;> simp <;> omega)]
  rw [sumW_add, sumW_add, sumW_add, sumW_mul, sumW_const]

/-- The exact step count: `T k L = t5(L) + 2k(L+1)2^L` with `9·t5(L)` as in the paper. -/
theorem T_closed (k L : Nat) :
    9 * T k L = 39 * (L * 2 ^ L) + 10 * 2 ^ L + 27 * L + (if L % 2 = 1 then 46 else 26)
      + 9 * (2 * k * (L + 1) * 2 ^ L) := by
  have hd := DC_sum k L L []
  simp only [List.nil_append] at hd
  have hs := sum_round k L
  have hr : roundC k L (List.replicate L 0) = 1 + L + blk k L + L := by
    unfold roundC
    rw [lsCost_rep, rsC_rep]
  have hb := SB_closed L
  have hc := SC_closed L
  have hrr := SR_closed L
  have hu := uC_closed L
  have hblk : (1 + blk k L) * 2 ^ L = 2 * 2 ^ L + 2 * k * (L + 1) * 2 ^ L := by
    unfold blk; rw [Nat.add_mul, Nat.add_mul]; omega
  have hd' : DC k L [] L + roundC k L (List.replicate L 0) = sumW (roundC k L) L := hd
  unfold T
  generalize 2 * k * (L + 1) * 2 ^ L = K at hblk ⊢
  generalize blk k L = bk at hr hblk hs hd'
  rcases Nat.mod_two_eq_zero_or_one L with hm | hm
  · have hm' : ¬ L % 2 = 1 := by omega
    simp only [hm, hm'] at hb hc ⊢; simp at hb hc ⊢; omega
  · simp only [hm] at hb hc ⊢; simp at hb hc ⊢; omega

end DLBAParity.Champ

/-!
# Main theorems: exact runtime of the 5-state base and of its spliced family

* `base5_halts_t5`: the table `<RA1RA1LE>LD_<RA0RB1LD---_<RC0RC0RA>LE_<RC0LD1LB>LE_<RB1RC0LE>LA`
  halts from the blank start on every tape length `L` after exactly `t5 L` steps,
  `9 * t5 L = (39L+10)·2^L + 27L + 46` (L odd) / `+ 26` (L even).
* `champ_halts`: with `k` passive sweep pairs spliced into the left-marker entry of D
  (`2k+5` states) the run halts after exactly `t5 L + 2k(L+1)·2^L` steps.
* `odd_lower`: every odd `n ≥ 5` has an `n`-state machine halting from `bbStartL n L` after
  `t` steps with `9t = ((9n-6)L + 9n-35)·2^L + 27L + 46/26`.
-/
namespace DLBAParity.Champ
open DLBAParity

/-- The exact runtime of the 5-state base on tape length `L`. -/
def t5 (L : Nat) : Nat := ((39 * L + 10) * 2 ^ L + 27 * L + (if L % 2 = 1 then 46 else 26)) / 9

theorem T_eq (k L : Nat) :
    T k L = t5 L + 2 * k * (L + 1) * 2 ^ L ∧
    9 * t5 L = (39 * L + 10) * 2 ^ L + 27 * L + (if L % 2 = 1 then 46 else 26) := by
  have h := T_closed k L
  have h0 := T_closed 0 L
  have hm : (39 * L + 10) * 2 ^ L = 39 * (L * 2 ^ L) + 10 * 2 ^ L := by
    rw [Nat.add_mul, Nat.mul_assoc]
  simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at h0
  unfold t5
  rw [hm]
  generalize 2 * k * (L + 1) * 2 ^ L = K at h
  split <;> split at h <;> split at h0 <;> omega

/-- **T2 (splice).** `k` passive sweep pairs at the left-marker entry of D (used `2^L` times)
add exactly `2k(L+1)·2^L` steps. -/
theorem champ_halts (k L : Nat) :
    HaltsAt (champ k) (bbStartL (2*k+5) L (by omega)) (t5 L + 2 * k * (L + 1) * 2 ^ L) := by
  have h := champ_haltsT k L
  rwa [(T_eq k L).1] at h

/-- **T1.** The 5-state base halts on tape length `L` after exactly `t5 L` steps. -/
theorem base5_halts_t5 (L : Nat) : HaltsAt base5 (bbStartL 5 L (by decide)) (t5 L) := by
  have h := champ_halts 0 L
  simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at h
  exact h

theorem t5_formula (L : Nat) :
    9 * t5 L = (39 * L + 10) * 2 ^ L + 27 * L + (if L % 2 = 1 then 46 else 26) := (T_eq 0 L).2

/-- **T3 (lower bound for odd `n ≥ 5`).** -/
theorem odd_lower (n L : Nat) (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    ∃ (h : 0 < n) (M : Machine n) (t : Nat), HaltsAt M (bbStartL n L h) t ∧
      9 * t + 6 * (L * 2 ^ L) + 35 * 2 ^ L =
        9 * n * (L * 2 ^ L) + 9 * n * 2 ^ L + 27 * L + (if L % 2 = 1 then 46 else 26) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 5 := ⟨(n - 5) / 2, by omega⟩
  refine ⟨by omega, champ k, _, champ_halts k L, ?_⟩
  have h := t5_formula L
  have e1 : 2 * k * (L + 1) * 2 ^ L = 2 * (k * (L * 2 ^ L)) + 2 * (k * 2 ^ L) := by
    grind
  have e2 : 9 * (2 * k + 5) * (L * 2 ^ L) = 18 * (k * (L * 2 ^ L)) + 45 * (L * 2 ^ L) := by
    grind
  have e3 : 9 * (2 * k + 5) * 2 ^ L = 18 * (k * 2 ^ L) + 45 * 2 ^ L := by
    grind
  have e4 : (39 * L + 10) * 2 ^ L = 39 * (L * 2 ^ L) + 10 * 2 ^ L := by
    rw [Nat.add_mul, Nat.mul_assoc]
  rw [e1, e2, e3]
  rw [e4] at h
  omega

end DLBAParity.Champ
