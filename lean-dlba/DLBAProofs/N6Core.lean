import DLBAProofs.StabT4

-- ===== (was N6TB.lean) =====
/-!
# n = 6 hand route, part 1: T5 with the halting-signature term (`t5_genb`).

`haltB M c` = number of signatures of the halting state towards the halting marker
(`b_X` of the paper: `pr sigL` for the left marker, `pr sigR` for the right marker).
`t5_genb` : t + b_X·2ⁿ + (n-2)·2^(n-2)·W ≤ n(n+1)2ⁿ + 1   (T5 is the case b_X ≥ 1).
-/
namespace Stab
open DLBAParity DP017

/-- `b_X`: signatures of the state of `c` towards the marker `c` stands on. -/
def haltB {q : Nat} (M : Machine q) (c : Config q) : Nat :=
  if c.head = 0 then pr (sigL M) c.state.val else pr (sigR M) c.state.val

/-- Entries moving right into `X` are at least as many as the right signatures of `X`. -/
theorem into_geR {q : Nat} (M : Machine q) (X : Nat) : pr (sigR M) X ≤ cnt (intoR M X) (2 * q) := by
  let r : Nat → Option Nat := fun e =>
    match resR M e with
    | some k => if k / 2 = X then some (k % 2) else none
    | none => none
  have h1 : cnt (fun w => sigR M (2 * X + w)) 2 ≤ cnt (fun e => (r e).isSome) (2 * q) := by
    apply cnt_image
    intro w hw hs
    have hs' : ∃ e, e < 2 * q ∧ resR M e = some (2 * X + w) := by simpa [sigR] using hs
    obtain ⟨e, he, hr⟩ := hs'
    refine ⟨e, he, ?_⟩
    simp only [r, hr]
    have : (2 * X + w) / 2 = X := by omega
    have : (2 * X + w) % 2 = w := by omega
    simp [*]
  have h2 : cnt (fun e => (r e).isSome) (2 * q) = cnt (intoR M X) (2 * q) := by
    apply cnt_ext; intro e _
    simp only [r, intoR]
    cases resR M e with
    | none => rfl
    | some k => by_cases hk : k / 2 = X <;> simp [hk]
  have h3 : cnt (fun w => sigR M (2 * X + w)) 2 = pr (sigR M) X := by
    simp [cnt, pr, b2n]
  omega

theorem into_geL {q : Nat} (M : Machine q) (X : Nat) : pr (sigL M) X ≤ cnt (intoL M X) (2 * q) := by
  let r : Nat → Option Nat := fun e =>
    match resL M e with
    | some k => if k / 2 = X then some (k % 2) else none
    | none => none
  have h1 : cnt (fun w => sigL M (2 * X + w)) 2 ≤ cnt (fun e => (r e).isSome) (2 * q) := by
    apply cnt_image
    intro w hw hs
    have hs' : ∃ e, e < 2 * q ∧ resL M e = some (2 * X + w) := by simpa [sigL] using hs
    obtain ⟨e, he, hr⟩ := hs'
    refine ⟨e, he, ?_⟩
    simp only [r, hr]
    have : (2 * X + w) / 2 = X := by omega
    have : (2 * X + w) % 2 = w := by omega
    simp [*]
  have h2 : cnt (fun e => (r e).isSome) (2 * q) = cnt (intoL M X) (2 * q) := by
    apply cnt_ext; intro e _
    simp only [r, intoL]
    cases resL M e with
    | none => rfl
    | some k => by_cases hk : k / 2 = X <;> simp [hk]
  have h3 : cnt (fun w => sigL M (2 * X + w)) 2 = pr (sigL M) X := by
    simp [cnt, pr, b2n]
  omega

/-- Sum over states of the complement counts. -/
theorem sum_not1 (g : Nat → Bool) (n j : Nat) (hj : j < n) :
    sumTo (fun s => cnt (fun x => !g (2 * s + bit x j)) (2 ^ n)) n + sumTo (pr g) n * 2 ^ (n - 1) =
      n * (2 * 2 ^ (n - 1)) := by
  rw [← sumTo_mul_right, ← sumTo_add, ← sumTo_const]
  exact sumTo_ext _ _ _ (fun s _ => cnt_not1 g s n j hj)

theorem t5_arithB (t T n m Mid SW v C0 C1 Cn Cn1 B : Nat) (hm : n = m + 2) (hT : t = T + 1)
    (hsplit : T ≤ C0 + C1 + m * Mid + Cn + Cn1)
    (hends : C0 + C1 + Cn + Cn1 + B ≤ 12 * n * v)
    (hMid : Mid + SW * v = n * (4 * v)) :
    t + B + m * v * SW ≤ n * (n + 1) * (4 * v) + 1 := by
  subst hm hT
  have h1 : m * Mid + m * (SW * v) = m * ((m + 2) * (4 * v)) := by rw [← Nat.mul_add, hMid]
  have e1 : m * v * SW = m * (SW * v) := by grind
  have e2 := ring1 m v
  omega

/-- **T5 with the `b_X` term.** -/
theorem t5_genb (n : Nat) (h : 0 < n) (hn : 3 ≤ n) (M : Machine n) (t : Nat)
    (hbal : Balanced M) (hh : HaltsAt M (bbStart n h) t) :
    1 ≤ haltB M (cfgOf M (bbStart n h) t) ∧
    t + haltB M (cfgOf M (bbStart n h) t) * 2 ^ n + (n - 2) * 2 ^ (n - 2) * sumTo (Wq M) n ≤
      n * (n + 1) * 2 ^ n + 1 := by
  obtain ⟨h0, hstep, hstop, hvalid, hnorep⟩ :=
    run_facts M (bbStart n h) n ⟨by simp [bbStart], by simp [bbStart]⟩ t hh
  generalize cfgOf M (bbStart n h) = cfg at h0 hstep hstop hvalid hnorep ⊢
  have hlen : ∀ i, i ≤ t → (cfg i).tape.length = n := fun i hi => (hvalid i hi).1
  have hhd : ∀ i, i ≤ t → (cfg i).head ≤ n + 1 := fun i hi => (hvalid i hi).2
  have hc0 : (cfg 0).head = 1 := by rw [h0]; rfl
  have hall := bal_entries M hbal
  have htt := Nat.le_refl t
  -- the run halts on a marker
  have hmark : (cfg t).head = 0 ∨ (cfg t).head = n + 1 := by
    rcases Nat.eq_zero_or_pos (cfg t).head with e | e
    · exact Or.inl e
    · rcases Nat.lt_or_ge (cfg t).head (n + 1) with e2 | e2
      · exfalso
        obtain ⟨b, hb⟩ := exists_get (cfg t).tape ((cfg t).head - 1) (by rw [hlen t htt]; omega)
        have ha := hall (2 * (cfg t).state.val + b.val)
          (by have := (cfg t).state.isLt; have := b.isLt; omega)
        simp only [Bool.or_eq_true] at ha
        rcases ha with hr | hl
        · exact halt_not_R M (cfg t) b (by omega) (by rw [hlen t htt]; omega) hb
            (isRe_of M _ b hr) hstop
        · exact halt_not_L M (cfg t) b (by omega) hb (isLe_of M _ b hl) hstop
      · exact Or.inr (by have := hhd t htt; omega)
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with e | e
    · subst e; rcases hmark with hm | hm <;> omega
    · exact e
  have hprev : ∀ i, 1 ≤ i → i ≤ t → step M (cfg (i - 1)) = some (cfg i) := by
    intro i h1 hi
    have := hstep (i - 1) (by omega)
    rwa [show i - 1 + 1 = i by omega] at this
  have hmv : ∀ i, 1 ≤ i → i ≤ t →
      (cfg i).head = (cfg (i - 1)).head + 1 ∨ (cfg (i - 1)).head = (cfg i).head + 1 :=
    fun i h1 hi => step_moves M _ _ (hprev i h1 hi)
  have hpos : ∀ i, i ≤ t → (cfg i).head ≠ 1 → 1 ≤ i := by
    intro i _ hne
    rcases Nat.eq_zero_or_pos i with e | e
    · subst e; exact absurd hc0 hne
    · exact e
  -- visit facts
  have vL0 : ∀ i, i ≤ t → (cfg i).head = 0 →
      sigL M (2 * (cfg i).state.val + bit (tapeNat (cfg i).tape) 0) = true := by
    intro i hi hh0
    have h1 := hpos i hi (by omega)
    have hm := hmv i h1 hi
    exact arrive_L M (cfg (i - 1)) (cfg i) n 0 (hlen (i - 1) (by omega)) (hprev i h1 hi)
      (by omega) (by omega) hh0
  have vRn : ∀ i, i ≤ t → (cfg i).head = n + 1 →
      sigR M (2 * (cfg i).state.val + bit (tapeNat (cfg i).tape) (n - 1)) = true := by
    intro i hi hhn
    have h1 := hpos i hi (by omega)
    have hm := hmv i h1 hi
    have hb := hhd (i - 1) (by omega)
    exact arrive_R M (cfg (i - 1)) (cfg i) n n (hlen (i - 1) (by omega)) (hprev i h1 hi)
      (by omega) (by omega) (Nat.le_refl _) hhn
  have vMid : ∀ i, i ≤ t → 2 ≤ (cfg i).head → (cfg i).head < n →
      (sigR M (2 * (cfg i).state.val + bit (tapeNat (cfg i).tape) ((cfg i).head - 2)) ||
       sigL M (2 * (cfg i).state.val + bit (tapeNat (cfg i).tape) (cfg i).head)) = true := by
    intro i hi h2 hn'
    have h1 := hpos i hi (by omega)
    rcases hmv i h1 hi with e | e
    · have := arrive_R M (cfg (i - 1)) (cfg i) n ((cfg i).head - 1) (hlen (i - 1) (by omega))
        (hprev i h1 hi) (by omega) (by omega) (by omega) (by omega)
      rw [show (cfg i).head - 1 - 1 = (cfg i).head - 2 by omega] at this
      simp [this]
    · have := arrive_L M (cfg (i - 1)) (cfg i) n (cfg i).head (hlen (i - 1) (by omega))
        (hprev i h1 hi) (by omega) (by omega) rfl
      simp [this]
  have nX : ∀ i, i < t → (cfg i).head = (cfg t).head → (cfg i).state ≠ (cfg t).state := by
    intro i hi hh' hs
    have := marker_halt M (cfg t) (cfg i) hstop hs hh'
      (by rw [hlen i (by omega), hlen t htt]) (by rw [hlen t htt]; exact hmark)
    rw [hstep i hi] at this; simp at this
  -- counting by head position, over the times `i < t - 1`
  let T := t - 1
  let C : Nat → Nat := fun hv => cnt (fun i => decide ((cfg i).head = hv)) T
  have hlenT : ∀ i, i < T → (cfg i).tape.length = n := fun i hi => hlen i (by omega)
  have hinjT : ∀ i j, i < j → j < T → cfg i ≠ cfg j :=
    fun i j hij hj => hnorep i j hij (by omega)
  have hpart : sumTo C (n + 2) = T :=
    cnt_heads (fun i => (cfg i).head) (n + 2) T (fun i hi => by have := hhd i (by omega); omega)
  let v := 2 ^ (n - 2)
  let u := 2 ^ (n - 1)
  have hu : u = 2 * v := by
    show 2 ^ (n - 1) = 2 * 2 ^ (n - 2)
    rw [show n - 1 = n - 2 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h2n : 2 ^ n = 4 * v := by
    show 2 ^ n = 4 * 2 ^ (n - 2)
    rw [show n = n - 2 + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
    simp only [show n - 2 + 1 + 1 - 2 = n - 2 by omega]; omega
  let Mid := sumTo (fun s => 4 * v - Wq M s * v) n
  have hmidC : ∀ hv, 2 ≤ hv → hv < n → C hv ≤ Mid := by
    intro hv h2 hvn
    calc C hv ≤ sumTo (fun s => cnt (fun x => sigR M (2 * s + bit x (hv - 2)) ||
          sigL M (2 * s + bit x hv)) (2 ^ n)) n :=
          head_count cfg T n hv _ hlenT hinjT (fun i hi hh' => by
            have := vMid i (by omega) (by omega) (by omega)
            rw [hh'] at this; exact this)
      _ = Mid := sumTo_ext _ _ _ (fun s _ => by
            have := cnt_mid M s n (hv - 2) hv (by omega) hvn
            change _ + Wq M s * v = 4 * v at this
            show _ = 4 * v - Wq M s * v; omega)
  have hMid : Mid + sumTo (Wq M) n * v = n * (4 * v) := by
    have e : sumTo (fun s => (4 * v - Wq M s * v) + Wq M s * v) n = sumTo (fun _ => 4 * v) n :=
      sumTo_ext _ _ _ (fun s _ => by have := Nat.mul_le_mul_right v (Wq_le M s); omega)
    show sumTo (fun s => 4 * v - Wq M s * v) n + _ = _
    rw [← sumTo_mul_right, ← sumTo_add, e, sumTo_const]
  have hsplit := sum_split2 C n Mid (by omega) hmidC
  -- generic bounds at the four end cells
  have hnR : nR M = n := hbal.1
  have hnL : nL M = n := hbal.2
  have sR : sumTo (fun s => pr (sigR M) s * u) n = n * u := by
    rw [sumTo_mul_right, sum_pr]; have e : cnt (sigR M) (2 * n) = n := hnR; rw [e]
  have sL : sumTo (fun s => pr (sigL M) s * u) n = n * u := by
    rw [sumTo_mul_right, sum_pr]; have e : cnt (sigL M) (2 * n) = n := hnL; rw [e]
  have sT : sumTo (fun s => cnt (fun _ => true) (2 ^ n)) n = n * (2 * u) := by
    rw [sumTo_ext _ (fun _ => 2 * u) _ (fun s _ => by rw [cnt_const]; simp [b2n]; omega),
      sumTo_const]
  have C0b : C 0 ≤ n * u := by
    calc C 0 ≤ sumTo (fun s => cnt (fun x => sigL M (2 * s + bit x 0)) (2 ^ n)) n :=
          head_count cfg T n 0 _ hlenT hinjT (fun i hi hh' => vL0 i (by omega) hh')
      _ = sumTo (fun s => pr (sigL M) s * u) n :=
          sumTo_ext _ _ _ (fun s _ => cnt_sig1 _ s n 0 (by omega))
      _ = n * u := sL
  have Cn1b : C (n + 1) ≤ n * u := by
    calc C (n + 1) ≤ sumTo (fun s => cnt (fun x => sigR M (2 * s + bit x (n - 1))) (2 ^ n)) n :=
          head_count cfg T n (n + 1) _ hlenT hinjT (fun i hi hh' => vRn i (by omega) hh')
      _ = sumTo (fun s => pr (sigR M) s * u) n :=
          sumTo_ext _ _ _ (fun s _ => cnt_sig1 _ s n (n - 1) (by omega))
      _ = n * u := sR
  have C1b : C 1 ≤ n * (2 * u) := by
    calc C 1 ≤ sumTo (fun s => cnt (fun _ => true) (2 ^ n)) n :=
          head_count cfg T n 1 (fun _ _ => true) hlenT hinjT (fun _ _ _ => rfl)
      _ = _ := sT
  have Cnb : C n ≤ n * (2 * u) := by
    calc C n ≤ sumTo (fun s => cnt (fun _ => true) (2 ^ n)) n :=
          head_count cfg T n n (fun _ _ => true) hlenT hinjT (fun _ _ _ => rfl)
      _ = _ := sT
  -- the halting side
  have hends : 1 ≤ haltB M (cfg t) ∧ C 0 + C 1 + C n + C (n + 1) + 2 * (haltB M (cfg t) * u) ≤ 6 * n * u := by
    have hlast := hprev t ht1 htt
    have hmt := hmv t ht1 htt
    have hb' := hhd (t - 1) (by omega)
    let X := (cfg t).state
    rcases hmark with hL | hR
    · -- left marker
      have hB : haltB M (cfg t) = pr (sigL M) X.val := by unfold haltB; rw [if_pos hL]
      rw [hB]
      have h1 : (cfg (t - 1)).head = 1 := by omega
      obtain ⟨b0, hb0⟩ := exists_get (cfg (t - 1)).tape 0 (by rw [hlen (t - 1) (by omega)]; omega)
      obtain ⟨w, hδ⟩ := step_L_full M (cfg (t - 1)) (cfg t) b0 (by omega) (by rw [h1]; exact hb0)
        hlast (by omega)
      have hsigX := sigL_of M _ b0 _ w hδ
      refine ⟨pr_pos _ _ w.val w.isLt hsigX, ?_⟩
      have C0' : C 0 + pr (sigL M) X.val * u ≤ n * u := by
        calc C 0 + pr (sigL M) X.val * u ≤ sumTo (fun s => cnt (fun x => sigL M (2 * s + bit x 0) &&
              !decide (s = X.val)) (2 ^ n)) n + pr (sigL M) X.val * u := by
              apply Nat.add_le_add_right
              apply head_count cfg T n 0 _ hlenT hinjT
              intro i hi hh'
              have h1 := vL0 i (by omega) hh'
              have h2 := nX i (by omega) (by rw [hh', hL])
              have h3 : (cfg i).state.val ≠ X.val := fun e => h2 (Fin.ext e)
              simp [h1, h3]
          _ ≤ sumTo (fun s => pr (sigL M) s * u) n := by
              apply sumTo_le_minus _ _ X.val _ n _ X.isLt
              · rw [cnt_sig1X _ _ _ n 0 (by omega)]; simp
              · intro s _
                rw [cnt_sig1X _ _ _ n 0 (by omega)]
                show _ ≤ _ * 2 ^ (n - 1)
                split <;> simp
          _ = n * u := sL
      have C1' : C 1 + pr (sigL M) X.val * u ≤ n * (2 * u) := by
        calc C 1 + pr (sigL M) X.val * u ≤ sumTo (fun s => cnt (fun x => !intoL M X.val (2 * s + bit x 0)) (2 ^ n)) n + pr (sigL M) X.val * u := by
              apply Nat.add_le_add_right
              apply head_count cfg T n 1 _ hlenT hinjT
              intro i hi hh'
              cases hI : intoL M X.val (2 * (cfg i).state.val + bit (tapeNat (cfg i).tape) 0)
              · rfl
              · exfalso
                obtain ⟨b, hb⟩ := exists_get (cfg i).tape 0 (by rw [hlen i (by omega)]; omega)
                rw [tapeNat_bit _ _ _ hb] at hI
                obtain ⟨q', w', hδ', hq'⟩ := intoL_step M _ b _ hI
                have hs := step_of_L M (cfg i) b q' w' (by omega) (by rw [hh']; exact hb) hδ'
                rw [hstep i (by omega)] at hs
                have e := Option.some.inj hs
                have := nX (i + 1) (by omega) (by rw [e, hL]; simp [hh'])
                exact this (by rw [e]; exact Fin.ext hq')
          _ ≤ n * (2 * u) := by
              have k := sum_not1 (intoL M X.val) n 0 (by omega)
              have hi : pr (sigL M) X.val ≤ sumTo (pr (intoL M X.val)) n := by
                rw [sum_pr]; exact into_geL M X.val
              have := Nat.mul_le_mul_right u hi
              change _ + _ * u = n * (2 * u) at k
              omega
      have e1 : n * (2 * u) = 2 * (n * u) := Nat.mul_left_comm _ _ _
      have e2 : 6 * n * u = 6 * (n * u) := Nat.mul_assoc _ _ _
      omega
    · -- right marker
      have hB : haltB M (cfg t) = pr (sigR M) X.val := by unfold haltB; rw [if_neg (show ¬ (cfg t).head = 0 by omega)]
      rw [hB]
      have h1 : (cfg (t - 1)).head = n := by omega
      obtain ⟨b0, hb0⟩ := exists_get (cfg (t - 1)).tape (n - 1) (by rw [hlen (t - 1) (by omega)]; omega)
      obtain ⟨w, hδ⟩ := step_R_full M (cfg (t - 1)) (cfg t) b0 (by omega) (by rw [h1]; exact hb0)
        hlast (by omega)
      have hsigX := sigR_of M _ b0 _ w hδ
      refine ⟨pr_pos _ _ w.val w.isLt hsigX, ?_⟩
      have Cn1' : C (n + 1) + pr (sigR M) X.val * u ≤ n * u := by
        calc C (n + 1) + pr (sigR M) X.val * u ≤ sumTo (fun s => cnt (fun x => sigR M (2 * s + bit x (n - 1)) &&
              !decide (s = X.val)) (2 ^ n)) n + pr (sigR M) X.val * u := by
              apply Nat.add_le_add_right
              apply head_count cfg T n (n + 1) _ hlenT hinjT
              intro i hi hh'
              have h1 := vRn i (by omega) hh'
              have h2 := nX i (by omega) (by rw [hh', hR])
              have h3 : (cfg i).state.val ≠ X.val := fun e => h2 (Fin.ext e)
              simp [h1, h3]
          _ ≤ sumTo (fun s => pr (sigR M) s * u) n := by
              apply sumTo_le_minus _ _ X.val _ n _ X.isLt
              · rw [cnt_sig1X _ _ _ n (n - 1) (by omega)]; simp
              · intro s _
                rw [cnt_sig1X _ _ _ n (n - 1) (by omega)]
                show _ ≤ _ * 2 ^ (n - 1)
                split <;> simp
          _ = n * u := sR
      have Cn' : C n + pr (sigR M) X.val * u ≤ n * (2 * u) := by
        calc C n + pr (sigR M) X.val * u ≤ sumTo (fun s => cnt (fun x => !intoR M X.val (2 * s + bit x (n - 1))) (2 ^ n)) n + pr (sigR M) X.val * u := by
              apply Nat.add_le_add_right
              apply head_count cfg T n n _ hlenT hinjT
              intro i hi hh'
              cases hI : intoR M X.val (2 * (cfg i).state.val + bit (tapeNat (cfg i).tape) (n - 1))
              · rfl
              · exfalso
                obtain ⟨b, hb⟩ := exists_get (cfg i).tape (n - 1) (by rw [hlen i (by omega)]; omega)
                rw [tapeNat_bit _ _ _ hb] at hI
                obtain ⟨q', w', hδ', hq'⟩ := intoR_step M _ b _ hI
                have hs := step_of_R M (cfg i) b q' w' (by omega) (by rw [hlen i (by omega)]; omega)
                  (by rw [hh']; exact hb) hδ'
                rw [hstep i (by omega)] at hs
                have e := Option.some.inj hs
                have := nX (i + 1) (by omega) (by rw [e, hR]; simp [hh'])
                exact this (by rw [e]; exact Fin.ext hq')
          _ ≤ n * (2 * u) := by
              have k := sum_not1 (intoR M X.val) n (n - 1) (by omega)
              have hi : pr (sigR M) X.val ≤ sumTo (pr (intoR M X.val)) n := by
                rw [sum_pr]; exact into_geR M X.val
              have := Nat.mul_le_mul_right u hi
              change _ + _ * u = n * (2 * u) at k
              omega
      have e1 : n * (2 * u) = 2 * (n * u) := Nat.mul_left_comm _ _ _
      have e2 : 6 * n * u = 6 * (n * u) := Nat.mul_assoc _ _ _
      omega
  -- assembly
  obtain ⟨hB1, hends⟩ := hends
  refine ⟨hB1, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hnm : n - 2 = m := by omega
  show t + haltB M (cfg t) * 2 ^ n + (n - 2) * v * sumTo (Wq M) n ≤ n * (n + 1) * 2 ^ n + 1
  rw [h2n, hnm]
  have hends' : C 0 + C 1 + C n + C (n + 1) + haltB M (cfg t) * (4 * v) ≤ 12 * n * v := by
    rw [hu] at hends
    have e3 : 2 * (haltB M (cfg t) * (2 * v)) = haltB M (cfg t) * (4 * v) := by grind
    have e4 : 6 * n * (2 * v) = 12 * n * v := by grind
    omega
  have hsplit' : T ≤ C 0 + C 1 + m * Mid + C n + C (n + 1) := by
    rw [hpart, hnm] at hsplit; exact hsplit
  exact t5_arithB t T n m Mid (sumTo (Wq M) n) v (C 0) (C 1) (C n) (C (n + 1)) _ hm
    (by omega) hsplit' hends' hMid

end Stab

namespace Stab
open DLBAParity DP017

/-- **n = 6 split.** A balanced 6-state table with an impure state either halts within 2433
steps, or has `W = Σ (2-a)(2-b) = 2` and halting-signature count `b_X ≤ 1`. -/
theorem t5_n6 (M : Machine 6) (t : Nat) (hbal : Balanced M) (himp : ∃ s, s < 6 ∧ ¬ Pure M s)
    (hh : HaltsAt M (bbStart 6 (by decide)) t) :
    t ≤ 2433 ∨ (sumTo (Wq M) 6 = 2 ∧ haltB M (cfgOf M (bbStart 6 (by decide)) t) ≤ 1) := by
  obtain ⟨hB1, hg⟩ := t5_genb 6 (by decide) (by decide) M t hbal hh
  obtain ⟨s0, hs0, hns⟩ := himp
  have hW : 2 ≤ sumTo (Wq M) 6 :=
    sumW_ge2 (pr (sigR M)) (pr (sigL M)) 6 (fun s _ => pr_le _ s) (fun s _ => pr_le _ s)
      (by rw [sum_pr]; exact hbal.1) (by rw [sum_pr]; exact hbal.2) (by decide) s0 hs0 hns
  generalize sumTo (Wq M) 6 = W at hg hW ⊢
  generalize haltB M (cfgOf M (bbStart 6 (by decide)) t) = B at hg hB1 ⊢
  simp only [show (6 : Nat) - 2 = 4 by rfl, show (2 : Nat) ^ 6 = 64 by rfl,
    show (2 : Nat) ^ 4 = 16 by rfl] at hg
  omega

end Stab

-- ===== (was N6Cls.lean) =====
/-!
# n = 6 hand route, part 2: the classes of `W = 2` (any even `n`).

With `a_s, b_s ≤ 2`, `Σ a = Σ b = n` (n even) and `Σ (2-a_s)(2-b_s) = 2`, the types are
* cls1: two states `(1,1)`, all others pure;
* cls3: one `(1,0)` state `P`, one `(1,2)` state `Q`, all others pure;
* cls2: one `(0,1)` state `P`, one `(2,1)` state `Q`, all others pure (mirror of cls3).
`w2_class` is the arithmetic statement, `w2_class_M` the machine form, and `w2_right1` the
right-halting form (`a_X = 1` leaves only cls1 with `X` a `(1,1)` state, or cls3 with `X ∈ {P, Q}`).
-/
namespace Stab
open DLBAParity DP017

theorem sumTo_split1 (f : Nat → Nat) (X : Nat) : ∀ n, X < n →
    sumTo f n = f X + sumTo (fun s => if s = X then 0 else f s) n := by
  intro n; induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro h
    simp only [sumTo]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | e
    · subst e
      have : sumTo (fun s => if s = X then 0 else f s) X = sumTo f X :=
        sumTo_ext _ _ _ (fun s hs => by simp [show s ≠ X by omega])
      simp [this]; omega
    · rw [ih e]; simp [show m ≠ X by omega]; omega

theorem sumTo_pos (f : Nat → Nat) : ∀ n, 0 < sumTo f n → ∃ s, s < n ∧ 0 < f s := by
  intro n; induction n with
  | zero => intro h; simp [sumTo] at h
  | succ m ih =>
    intro h; simp only [sumTo] at h
    rcases Nat.eq_zero_or_pos (f m) with e | e
    · obtain ⟨s, hs, hf⟩ := ih (by omega); exact ⟨s, by omega, hf⟩
    · exact ⟨m, by omega, e⟩

theorem sumTo_zero_all (f : Nat → Nat) (n : Nat) (h : sumTo f n = 0) : ∀ s, s < n → f s = 0 := by
  intro s hs; have := sumTo_term f s n hs; omega

theorem sumTo_zero_fn (n : Nat) : sumTo (fun _ => 0) n = 0 := by
  rw [sumTo_const]; simp

/-- Per-state type facts. -/
theorem typ_facts (x y : Nat) (hx : x ≤ 2) (hy : y ≤ 2) :
    2 ≤ x + y + (2 - x) * (2 - y) ∧
    ((2 - x) * (2 - y) ≤ 2 → (x + y + (2 - x) * (2 - y) = 2 ↔ ((x = 2 ∧ y = 0) ∨ (x = 0 ∧ y = 2)))) ∧
    ((2 - x) * (2 - y) = 1 ↔ (x = 1 ∧ y = 1)) ∧
    ((2 - x) * (2 - y) = 2 ↔ ((x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1))) ∧
    ((2 - x) * (2 - y) = 0 → x + y = 3 → ((x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1))) := by
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2) with rfl | rfl | rfl <;>
  rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl <;> simp

/-- Pure-or-two-states: shape of the three classes. -/
def OthersPure (a b : Nat → Nat) (n Y Z : Nat) : Prop :=
  ∀ s, s < n → s ≠ Y → s ≠ Z → (a s = 2 ∧ b s = 0) ∨ (a s = 0 ∧ b s = 2)

theorem w2_class (a b : Nat → Nat) (n : Nat) (hev : n % 2 = 0)
    (ha : ∀ s, s < n → a s ≤ 2) (hb : ∀ s, s < n → b s ≤ 2)
    (hA : sumTo a n = n) (hB : sumTo b n = n)
    (hW : sumTo (fun s => (2 - a s) * (2 - b s)) n = 2) :
    (∃ Y Z, Y < n ∧ Z < n ∧ Y ≠ Z ∧ a Y = 1 ∧ b Y = 1 ∧ a Z = 1 ∧ b Z = 1 ∧ OthersPure a b n Y Z) ∨
    (∃ P Q, P < n ∧ Q < n ∧ P ≠ Q ∧ a P = 1 ∧ b P = 0 ∧ a Q = 1 ∧ b Q = 2 ∧ OthersPure a b n P Q) ∨
    (∃ P Q, P < n ∧ Q < n ∧ P ≠ Q ∧ a P = 0 ∧ b P = 1 ∧ a Q = 2 ∧ b Q = 1 ∧ OthersPure a b n P Q) := by
  let w : Nat → Nat := fun s => (2 - a s) * (2 - b s)
  let e : Nat → Nat := fun s => a s + b s + w s - 2
  have hT : ∀ s, s < n →
      2 ≤ a s + b s + w s ∧
      (w s ≤ 2 → (a s + b s + w s = 2 ↔ ((a s = 2 ∧ b s = 0) ∨ (a s = 0 ∧ b s = 2)))) ∧
      (w s = 1 ↔ (a s = 1 ∧ b s = 1)) ∧
      (w s = 2 ↔ ((a s = 1 ∧ b s = 0) ∨ (a s = 0 ∧ b s = 1))) ∧
      (w s = 0 → a s + b s = 3 → ((a s = 1 ∧ b s = 2) ∨ (a s = 2 ∧ b s = 1))) :=
    fun s hs => typ_facts (a s) (b s) (ha s hs) (hb s hs)
  have he : ∀ s, e s = a s + b s + w s - 2 := fun _ => rfl
  have hW' : sumTo w n = 2 := hW
  have hwle : ∀ s, s < n → w s ≤ 2 := fun s hs => by have := sumTo_term w s n hs; omega
  have hE : sumTo e n = 2 := by
    have h1 : sumTo (fun s => e s + 2) n = sumTo (fun s => a s + (b s + w s)) n :=
      sumTo_ext _ _ _ (fun s hs => by have := (hT s hs).1; show a s + b s + w s - 2 + 2 = _; omega)
    rw [sumTo_add, sumTo_add, sumTo_add, sumTo_const, hA, hB, hW'] at h1
    omega
  have hpure : ∀ s, s < n → e s = 0 → (a s = 2 ∧ b s = 0) ∨ (a s = 0 ∧ b s = 2) := by
    intro s hs h0
    have h1 := (hT s hs).1
    exact ((hT s hs).2.1 (hwle s hs)).1 (by show a s + b s + w s = 2; simp only [e] at h0; omega)
  -- the zero-rest lemma for two removed states
  have rest2 : ∀ Y Z, Y < n → Z < n → Y ≠ Z → e Y + e Z = 2 → OthersPure a b n Y Z := by
    intro Y Z hY hZ hYZ hs
    have h1 := sumTo_split1 e Y n hY
    have h2 := sumTo_split1 (fun s => if s = Y then 0 else e s) Z n hZ
    simp only [show Z ≠ Y from fun h => hYZ h.symm, if_false] at h2
    intro s hs hsY hsZ
    apply hpure s hs
    have h3 : sumTo (fun s => if s = Z then 0 else if s = Y then 0 else e s) n = 0 := by omega
    have := sumTo_zero_all _ n h3 s hs
    simpa [hsY, hsZ] using this
  obtain ⟨P, hP, hwP⟩ := sumTo_pos w n (by omega)
  have hsP := sumTo_split1 w P n hP
  rcases (by have := hwle P hP; omega : w P = 1 ∨ w P = 2) with h1 | h2
  · -- cls1
    have hP11 := ((hT P hP).2.2.1).1 h1
    obtain ⟨Z, hZ, hwZ⟩ := sumTo_pos _ n (by omega : 0 < sumTo (fun s => if s = P then 0 else w s) n)
    have hZP : Z ≠ P := by intro h; subst h; simp at hwZ
    simp only [hZP, if_false] at hwZ
    have hsZ := sumTo_split1 (fun s => if s = P then 0 else w s) Z n hZ
    simp only [hZP, if_false] at hsZ
    have hZ1 : w Z = 1 := by omega
    have hZ11 := ((hT Z hZ).2.2.1).1 hZ1
    refine Or.inl ⟨P, Z, hP, hZ, fun h => hZP h.symm, hP11.1, hP11.2, hZ11.1, hZ11.2, ?_⟩
    apply rest2 P Z hP hZ (fun h => hZP h.symm)
    show (a P + b P + w P - 2) + (a Z + b Z + w Z - 2) = 2
    omega
  · -- one state with w = 2
    have hP2 := ((hT P hP).2.2.2.1).1 h2
    have hw0 : sumTo (fun s => if s = P then 0 else w s) n = 0 := by omega
    have heP : e P = 1 := by show a P + b P + w P - 2 = 1; rcases hP2 with ⟨x, y⟩ | ⟨x, y⟩ <;> omega
    have hsE := sumTo_split1 e P n hP
    obtain ⟨Q, hQ, heQ⟩ := sumTo_pos _ n (by omega : 0 < sumTo (fun s => if s = P then 0 else e s) n)
    have hQP : Q ≠ P := by intro h; subst h; simp at heQ
    simp only [hQP, if_false] at heQ
    have hsQ := sumTo_split1 (fun s => if s = P then 0 else e s) Q n hQ
    simp only [hQP, if_false] at hsQ
    have heQ1 : e Q = 1 := by omega
    have hwQ : w Q = 0 := by
      have := sumTo_zero_all _ n hw0 Q hQ; simpa [hQP] using this
    have hdQ : a Q + b Q = 3 := by
      have : a Q + b Q + w Q - 2 = 1 := heQ1
      omega
    have hQt := (hT Q hQ).2.2.2.2 hwQ hdQ
    have hrest := rest2 P Q hP hQ (fun h => hQP h.symm) (by omega)
    -- parity of Σ a
    have hpar : sumTo a n % 2 = sumTo (fun s => if s = P then a P else if s = Q then a Q else 0) n % 2 := by
      apply sumTo_mod2
      intro s hs
      by_cases h1 : s = P
      · simp [h1]
      · by_cases h2' : s = Q
        · simp [h1, h2', hQP]
        · simp only [h1, h2', if_false]
          rcases hrest s hs h1 h2' with ⟨x, _⟩ | ⟨x, _⟩ <;> omega
    have hg : sumTo (fun s => if s = P then a P else if s = Q then a Q else 0) n = a P + a Q := by
      rw [sumTo_split1 _ P n hP]
      simp only [if_true]
      rw [sumTo_split1 _ Q n hQ]
      simp only [hQP, if_false, if_true]
      have : sumTo (fun s => if s = Q then 0 else if s = P then 0 else if s = P then a P else
          if s = Q then a Q else 0) n = 0 := by
        have e0 : sumTo (fun s => if s = Q then 0 else if s = P then 0 else if s = P then a P else
            if s = Q then a Q else 0) n = sumTo (fun _ => 0) n := by
          apply sumTo_ext; intro s _
          by_cases h1 : s = Q <;> by_cases h2 : s = P <;> simp [h1, h2]
        rw [e0, sumTo_zero_fn]
      omega
    rw [hA, hg] at hpar
    rcases hP2 with ⟨x, y⟩ | ⟨x, y⟩ <;> rcases hQt with ⟨x', y'⟩ | ⟨x', y'⟩
    · exact Or.inr (Or.inl ⟨P, Q, hP, hQ, fun h => hQP h.symm, x, y, x', y', hrest⟩)
    · omega
    · omega
    · exact Or.inr (Or.inr ⟨P, Q, hP, hQ, fun h => hQP h.symm, x, y, x', y', hrest⟩)

/-- Machine form, with `a = pr (sigR M)`, `b = pr (sigL M)`. -/
theorem w2_class_M {n : Nat} (M : Machine n) (hev : n % 2 = 0) (hbal : Balanced M)
    (hW : sumTo (Wq M) n = 2) :
    let a := pr (sigR M); let b := pr (sigL M)
    (∃ Y Z, Y < n ∧ Z < n ∧ Y ≠ Z ∧ a Y = 1 ∧ b Y = 1 ∧ a Z = 1 ∧ b Z = 1 ∧ OthersPure a b n Y Z) ∨
    (∃ P Q, P < n ∧ Q < n ∧ P ≠ Q ∧ a P = 1 ∧ b P = 0 ∧ a Q = 1 ∧ b Q = 2 ∧ OthersPure a b n P Q) ∨
    (∃ P Q, P < n ∧ Q < n ∧ P ≠ Q ∧ a P = 0 ∧ b P = 1 ∧ a Q = 2 ∧ b Q = 1 ∧ OthersPure a b n P Q) :=
  w2_class _ _ n hev (fun s _ => pr_le _ s) (fun s _ => pr_le _ s)
    (by rw [sum_pr]; exact hbal.1) (by rw [sum_pr]; exact hbal.2) hW

/-- Right halting state with one right signature (`a_X = 1`): cls1 with `X` one of the two
`(1,1)` states, or cls3 with `X` the `(1,0)` state `P` or the `(1,2)` state `Q`. -/
theorem w2_right1 {n : Nat} (M : Machine n) (hev : n % 2 = 0) (hbal : Balanced M)
    (hW : sumTo (Wq M) n = 2) (X : Nat) (hX : X < n) (haX : pr (sigR M) X = 1) :
    let a := pr (sigR M); let b := pr (sigL M)
    (∃ Z, Z < n ∧ X ≠ Z ∧ a X = 1 ∧ b X = 1 ∧ a Z = 1 ∧ b Z = 1 ∧ OthersPure a b n X Z) ∨
    (∃ P Q, P < n ∧ Q < n ∧ P ≠ Q ∧ a P = 1 ∧ b P = 0 ∧ a Q = 1 ∧ b Q = 2 ∧ OthersPure a b n P Q ∧
      (X = P ∨ X = Q)) := by
  intro a b
  rcases w2_class_M M hev hbal hW with ⟨Y, Z, hY, hZ, hYZ, h1, h2, h3, h4, hr⟩ |
    ⟨P, Q, hP, hQ, hPQ, h1, h2, h3, h4, hr⟩ | ⟨P, Q, hP, hQ, hPQ, h1, h2, h3, h4, hr⟩
  · left
    by_cases eY : X = Y
    · subst eY; exact ⟨Z, hZ, hYZ, h1, h2, h3, h4, hr⟩
    · by_cases eZ : X = Z
      · subst eZ
        refine ⟨Y, hY, fun h => hYZ h.symm, h3, h4, h1, h2, ?_⟩
        intro s hs h1' h2'; exact hr s hs h2' h1'
      · exfalso; rcases hr X hX eY eZ with ⟨x, _⟩ | ⟨x, _⟩ <;> simp_all [a]
  · right
    refine ⟨P, Q, hP, hQ, hPQ, h1, h2, h3, h4, hr, ?_⟩
    by_cases eP : X = P
    · exact Or.inl eP
    · by_cases eQ : X = Q
      · exact Or.inr eQ
      · exfalso; rcases hr X hX eP eQ with ⟨x, _⟩ | ⟨x, _⟩ <;> simp_all [a]
  · exfalso
    by_cases eP : X = P
    · subst eP; simp_all [a]
    · by_cases eQ : X = Q
      · subst eQ; simp_all [a]
      · rcases hr X hX eP eQ with ⟨x, _⟩ | ⟨x, _⟩ <;> simp_all [a]

end Stab

-- ===== (was N6Graph.lean) =====
/-!
# n = 6 hand route, part 3: generic static-graph lemmas and the counting frame.

Window convention: a configuration is *visited* (`Vis cfg t c`) if it occurs at a time
`i` with `i + 1 < t`, i.e. in `[0, t-2]` (the times T5 counts).  With this window
* every halting configuration and every predecessor of a halting configuration is unvisited
  (`unvis_halt`, `unvis_halt_pred`) — including `cfg t` and `cfg (t-1)`;
* a configuration ≠ `cfg 0` all of whose predecessors are unvisited is unvisited
  (`unvis_allpred`; `unvis_nopred` for sources);
* a visited configuration flowing into a halting one does so along the run
  (`vis_into_halt`): so sink trees of sinks ≠ `cfg t` are unvisited (`unvis_sink_other`),
  depth-2 nodes of the tree of `cfg t` are unvisited unless their child is `cfg (t-1)`
  (`unvis_depth2`), and at most ONE visited node per depth (`vis_halt_depth_unique`);
* predecessors: per direction at most one (`predR_unique`, `predL_unique`, balanced tables);
  a predecessor standing on the right marker uses a marker entry into the state
  (`pred_rmarker`), so states not fed by the right marker have only left-side predecessors
  on cell `L` (`pred_unfed_R`); same on the left (`pred_lmarker`, `pred_unfed_L`).
* `count_frame`: if every visited configuration satisfies `Q head state tape`, then
  `t - 1 ≤ Σ_{h ≤ L+1} Σ_{s<q} #{x < 2^L : Q h s x}`.
-/
namespace Stab
open DLBAParity DP017

/-- Facts of a halting run of length `t` on `L` work cells. -/
structure RunL {q : Nat} (M : Machine q) (cfg : Nat → Config q) (t L : Nat) : Prop where
  step_ok : ∀ i, i < t → step M (cfg i) = some (cfg (i + 1))
  halt : step M (cfg t) = none
  len : ∀ i, i ≤ t → (cfg i).tape.length = L
  hd : ∀ i, i ≤ t → (cfg i).head ≤ L + 1
  norep : ∀ i j, i < j → j ≤ t → cfg i ≠ cfg j

theorem runL_of {q : Nat} (M : Machine q) (c0 : Config q) (L t : Nat)
    (hv0 : c0.tape.length = L ∧ c0.head ≤ L + 1) (hh : HaltsAt M c0 t) :
    RunL M (cfgOf M c0) t L ∧ cfgOf M c0 0 = c0 := by
  obtain ⟨h0, hstep, hstop, hvalid, hnorep⟩ := run_facts M c0 L hv0 t hh
  exact ⟨⟨hstep, hstop, fun i hi => (hvalid i hi).1, fun i hi => (hvalid i hi).2, hnorep⟩, h0⟩

/-- The busy beaver run. -/
theorem runL_bb (n : Nat) (h : 0 < n) (M : Machine n) (t : Nat) (hh : HaltsAt M (bbStart n h) t) :
    RunL M (cfgOf M (bbStart n h)) t n ∧ cfgOf M (bbStart n h) 0 = bbStart n h :=
  runL_of M _ n t ⟨by simp [bbStart], by simp [bbStart]⟩ hh

/-- Visited in the window `[0, t-2]`. -/
def Vis {q : Nat} (cfg : Nat → Config q) (t : Nat) (c : Config q) : Prop := ∃ i, i + 1 < t ∧ cfg i = c

section
variable {q : Nat} {M : Machine q} {cfg : Nat → Config q} {t L : Nat}

theorem vis_pred (hr : RunL M cfg t L) (c : Config q) (h0 : c ≠ cfg 0) (hv : Vis cfg t c) :
    ∃ y, step M y = some c ∧ Vis cfg t y := by
  obtain ⟨i, hi, rfl⟩ := hv
  rcases Nat.eq_zero_or_pos i with e | e
  · subst e; exact absurd rfl h0
  · refine ⟨cfg (i - 1), ?_, i - 1, by omega, rfl⟩
    have := hr.step_ok (i - 1) (by omega)
    rwa [show i - 1 + 1 = i by omega] at this

/-- (b) All predecessors unvisited (and not the start) ⟹ unvisited. -/
theorem unvis_allpred (hr : RunL M cfg t L) (c : Config q) (h0 : c ≠ cfg 0)
    (hp : ∀ y, step M y = some c → ¬ Vis cfg t y) : ¬ Vis cfg t c := by
  intro hv
  obtain ⟨y, hy, hvy⟩ := vis_pred hr c h0 hv
  exact hp y hy hvy

/-- (a) No predecessor (and not the start) ⟹ unvisited. -/
theorem unvis_nopred (hr : RunL M cfg t L) (c : Config q) (h0 : c ≠ cfg 0)
    (hp : ∀ y, step M y ≠ some c) : ¬ Vis cfg t c :=
  unvis_allpred hr c h0 (fun y hy => absurd hy (hp y))

/-- Halting configurations are unvisited. -/
theorem unvis_halt (hr : RunL M cfg t L) (c : Config q) (hz : step M c = none) : ¬ Vis cfg t c := by
  rintro ⟨i, hi, rfl⟩
  rw [hr.step_ok i (by omega)] at hz; cases hz

/-- Predecessors of halting configurations are unvisited (window `[0, t-2]`). -/
theorem unvis_halt_pred (hr : RunL M cfg t L) (y c : Config q) (hs : step M y = some c)
    (hz : step M c = none) : ¬ Vis cfg t y := by
  rintro ⟨i, hi, rfl⟩
  rw [hr.step_ok i (by omega)] at hs
  rw [← Option.some.inj hs, hr.step_ok (i + 1) (by omega)] at hz; cases hz

theorem runL_reach (hr : RunL M cfg t L) : ∀ k i, i + k = t → run M k (cfg i) = some (cfg t) := by
  intro k; induction k with
  | zero => intro i h; simp [run]; rw [← h]; rfl
  | succ k ih =>
    intro i h
    simp only [run, hr.step_ok i (by omega), Option.bind_some]
    exact ih (i + 1) (by omega)

/-- A visited configuration reaching a halting one does so along the run. -/
theorem vis_into_halt (hr : RunL M cfg t L) (y z : Config q) (d : Nat) (hv : Vis cfg t y)
    (hrun : run M d y = some z) (hz : step M z = none) :
    z = cfg t ∧ ∃ i, i + 1 < t ∧ cfg i = y ∧ i + d = t := by
  obtain ⟨i, hi, rfl⟩ := hv
  have h2 := runL_reach hr (t - i) i (by omega)
  have := haltsAt_unique M (cfg i) d (t - i) ⟨z, hrun, hz⟩ ⟨cfg t, h2, hr.halt⟩
  subst this
  rw [hrun] at h2
  exact ⟨Option.some.inj h2, i, hi, rfl, by omega⟩

/-- (c) Sink trees of halting configurations other than `cfg t` are unvisited. -/
theorem unvis_sink_other (hr : RunL M cfg t L) (y z : Config q) (d : Nat)
    (hrun : run M d y = some z) (hz : step M z = none) (hne : z ≠ cfg t) : ¬ Vis cfg t y :=
  fun hv => hne (vis_into_halt hr y z d hv hrun hz).1

/-- At each depth, at most one visited configuration flows into a halting one. -/
theorem vis_halt_depth_unique (hr : RunL M cfg t L) (y y' z z' : Config q) (d : Nat)
    (hv : Vis cfg t y) (hv' : Vis cfg t y') (h1 : run M d y = some z) (hz : step M z = none)
    (h1' : run M d y' = some z') (hz' : step M z' = none) : y = y' := by
  obtain ⟨_, i, _, rfl, hi⟩ := vis_into_halt hr y z d hv h1 hz
  obtain ⟨_, j, _, rfl, hj⟩ := vis_into_halt hr y' z' d hv' h1' hz'
  rw [show i = j by omega]

/-- Depth 2: `y2 → y1 → z` halting, `y1 ≠ cfg (t-1)` ⟹ `y2` unvisited. -/
theorem unvis_depth2 (hr : RunL M cfg t L) (y2 y1 z : Config q) (h21 : step M y2 = some y1)
    (h1z : step M y1 = some z) (hz : step M z = none) (hne : y1 ≠ cfg (t - 1)) : ¬ Vis cfg t y2 := by
  intro hv
  have hrun : run M 2 y2 = some z := by simp [run, h21, h1z]
  obtain ⟨_, i, hi, hci, hit⟩ := vis_into_halt hr y2 z 2 hv hrun hz
  apply hne
  have := hr.step_ok i (by omega)
  rw [hci, h21] at this
  rw [Option.some.inj this, show t - 1 = i + 1 by omega]

end

/-! ## Predecessor structure -/

theorem cfg_eq {q : Nat} (c d : Config q) (h1 : c.state = d.state) (h2 : c.head = d.head)
    (h3 : c.tape = d.tape) : c = d := by
  cases c; cases d; simp_all

/-- A right move from a work cell: the entry, and the successor's shape. -/
theorem stepR_shape {q : Nat} (M : Machine q) (y c : Config q) (hy : 1 ≤ y.head)
    (hyl : y.head ≤ y.tape.length) (hs : step M y = some c) (hd : c.head = y.head + 1) :
    ∃ b w : Fin 2, y.tape[y.head - 1]? = some b ∧
      M.δ y.state (.work b) = some (c.state, .work w, .R) ∧ c.tape = y.tape.set (y.head - 1) w := by
  obtain ⟨b, hb⟩ := exists_get y.tape (y.head - 1) (by omega)
  obtain ⟨w, hδ⟩ := step_R_full M y c b (by omega) hb hs hd
  have := step_of_R M y b c.state w (by omega) hyl hb hδ
  rw [hs] at this
  refine ⟨b, w, hb, hδ, ?_⟩
  rw [Option.some.inj this]

theorem stepL_shape {q : Nat} (M : Machine q) (y c : Config q) (hy : 1 ≤ y.head)
    (hyl : y.head ≤ y.tape.length) (hs : step M y = some c) (hd : c.head + 1 = y.head) :
    ∃ b w : Fin 2, y.tape[y.head - 1]? = some b ∧
      M.δ y.state (.work b) = some (c.state, .work w, .L) ∧ c.tape = y.tape.set (y.head - 1) w := by
  obtain ⟨b, hb⟩ := exists_get y.tape (y.head - 1) (by omega)
  obtain ⟨w, hδ⟩ := step_L_full M y c b (by omega) hb hs hd
  have := step_of_L M y b c.state w (by omega) hb hδ
  rw [hs] at this
  refine ⟨b, w, hb, hδ, ?_⟩
  rw [Option.some.inj this]

/-- Balanced: at most one predecessor by a right move from a work cell. -/
theorem predR_unique {n : Nat} (M : Machine n) (hbal : Balanced M) (y y' c : Config n)
    (hy : 1 ≤ y.head) (hyl : y.head ≤ y.tape.length) (hy' : 1 ≤ y'.head) (hyl' : y'.head ≤ y'.tape.length)
    (hs : step M y = some c) (hs' : step M y' = some c)
    (hd : c.head = y.head + 1) (hd' : c.head = y'.head + 1) : y = y' := by
  obtain ⟨b, w, hb, hδ, ht⟩ := stepR_shape M y c hy hyl hs hd
  obtain ⟨b', w', hb', hδ', ht'⟩ := stepR_shape M y' c hy' hyl' hs' hd'
  have hh : y.head = y'.head := by omega
  have hw : w = w' := by
    have e1 := get_set_self y.tape (y.head - 1) w (by omega)
    have e2 := get_set_self y'.tape (y'.head - 1) w' (by omega)
    rw [← ht, hh] at e1; rw [← ht'] at e2
    rw [e1] at e2; exact Option.some.inj e2
  subst hw
  have r1 := resR_of M y.state b c.state w hδ
  have r2 := resR_of M y'.state b' c.state w hδ'
  have he := resR_inj M hbal _ _ _ (by have := y.state.isLt; have := b.isLt; omega)
    (by have := y'.state.isLt; have := b'.isLt; omega) r1 r2
  have hst : y.state = y'.state := Fin.ext (by have := b.isLt; have := b'.isLt; omega)
  have hbb : b = b' := Fin.ext (by have := b.isLt; have := b'.isLt; omega)
  subst hbb
  apply cfg_eq _ _ hst hh
  have t1 := tape_reset y.tape (y.head - 1) b w hb
  have t2 := tape_reset y'.tape (y'.head - 1) b w hb'
  rw [← ht] at t1; rw [← ht', ← hh] at t2
  rw [← t1, ← t2]

/-- Balanced: at most one predecessor by a left move from a work cell. -/
theorem predL_unique {n : Nat} (M : Machine n) (hbal : Balanced M) (y y' c : Config n)
    (hy : 1 ≤ y.head) (hyl : y.head ≤ y.tape.length) (hy' : 1 ≤ y'.head) (hyl' : y'.head ≤ y'.tape.length)
    (hs : step M y = some c) (hs' : step M y' = some c)
    (hd : c.head + 1 = y.head) (hd' : c.head + 1 = y'.head) : y = y' := by
  obtain ⟨b, w, hb, hδ, ht⟩ := stepL_shape M y c hy hyl hs hd
  obtain ⟨b', w', hb', hδ', ht'⟩ := stepL_shape M y' c hy' hyl' hs' hd'
  have hh : y.head = y'.head := by omega
  have hw : w = w' := by
    have e1 := get_set_self y.tape (y.head - 1) w (by omega)
    have e2 := get_set_self y'.tape (y'.head - 1) w' (by omega)
    rw [← ht, hh] at e1; rw [← ht'] at e2
    rw [e1] at e2; exact Option.some.inj e2
  subst hw
  have r1 := resL_of M y.state b c.state w hδ
  have r2 := resL_of M y'.state b' c.state w hδ'
  have he := resL_inj M hbal _ _ _ (by have := y.state.isLt; have := b.isLt; omega)
    (by have := y'.state.isLt; have := b'.isLt; omega) r1 r2
  have hst : y.state = y'.state := Fin.ext (by have := b.isLt; have := b'.isLt; omega)
  have hbb : b = b' := Fin.ext (by have := b.isLt; have := b'.isLt; omega)
  subst hbb
  apply cfg_eq _ _ hst hh
  have t1 := tape_reset y.tape (y.head - 1) b w hb
  have t2 := tape_reset y'.tape (y'.head - 1) b w hb'
  rw [← ht] at t1; rw [← ht', ← hh] at t2
  rw [← t1, ← t2]

/-- A step from the right marker. -/
theorem pred_rmarker {q : Nat} (M : Machine q) (y c : Config q) (hy : y.head = y.tape.length + 1)
    (hs : step M y = some c) :
    M.δ y.state .rend = some (c.state, .rend, .L) ∧ c.head = y.tape.length ∧ c.tape = y.tape := by
  have rd : DLBAParity.read y = .rend := by
    unfold DLBAParity.read
    simp [hy]
  unfold step at hs
  rw [rd] at hs
  rcases hδ : M.δ y.state .rend with _ | ⟨q', s, dir⟩
  · simp [hδ] at hs
  · rw [hδ] at hs
    cases s <;> cases dir <;> simp [hy, Nat.not_succ_le_self] at hs
    subst hs; simp

/-- A step from the left marker. -/
theorem pred_lmarker {q : Nat} (M : Machine q) (y c : Config q) (hy : y.head = 0)
    (hs : step M y = some c) :
    M.δ y.state .lend = some (c.state, .lend, .R) ∧ c.head = 1 ∧ c.tape = y.tape := by
  have rd : DLBAParity.read y = .lend := by
    unfold DLBAParity.read
    simp [hy]
  unfold step at hs
  rw [rd] at hs
  rcases hδ : M.δ y.state .lend with _ | ⟨q', s, dir⟩
  · simp [hδ] at hs
  · rw [hδ] at hs
    cases s <;> cases dir <;> simp [hy] at hs
    subst hs; simp [hy]

/-- `s` is fed by the right marker: some marker entry moves left into `s`. -/
def FedR {q : Nat} (M : Machine q) (s : Fin q) : Prop := ∃ s', M.δ s' .rend = some (s, .rend, .L)
/-- `s` is fed by the left marker. -/
def FedL {q : Nat} (M : Machine q) (s : Fin q) : Prop := ∃ s', M.δ s' .lend = some (s, .lend, .R)

/-- (d) An unfed state on the last work cell has only predecessors on the cell to its left. -/
theorem pred_unfed_R {q : Nat} (M : Machine q) (L : Nat) (y c : Config q) (hl : y.tape.length = L)
    (hc : c.head = L) (hf : ¬ FedR M c.state) (hs : step M y = some c) :
    y.head + 1 = c.head := by
  rcases step_moves M y c hs with e | e
  · omega
  · exfalso
    exact hf ⟨y.state, (pred_rmarker M y c (by omega) hs).1⟩

theorem pred_unfed_L {q : Nat} (M : Machine q) (y c : Config q) (hc : c.head = 1)
    (hf : ¬ FedL M c.state) (hs : step M y = some c) : c.head + 1 = y.head := by
  rcases step_moves M y c hs with e | e
  · exfalso
    exact hf ⟨y.state, (pred_lmarker M y c (by omega) hs).1⟩
  · omega

/-! ## Counting frame -/

/-- Every visited configuration satisfies `Q head state tapeNat` ⟹ `t - 1` is at most the
number of `(h, s, x)`, `h ≤ L + 1`, `s < q`, `x < 2^L` with `Q h s x`. -/
theorem count_frame {q : Nat} (M : Machine q) (cfg : Nat → Config q) (t L : Nat) (hr : RunL M cfg t L)
    (Q : Nat → Nat → Nat → Bool)
    (hQ : ∀ c, Vis cfg t c → Q c.head c.state.val (tapeNat c.tape) = true) :
    t - 1 ≤ sumTo (fun h => sumTo (fun s => cnt (Q h s) (2 ^ L)) q) (L + 2) := by
  have hpart := cnt_heads (fun i => (cfg i).head) (L + 2) (t - 1)
    (fun i hi => by have := hr.hd i (by omega); omega)
  rw [← hpart]
  apply sumTo_le
  intro h _
  exact head_count cfg (t - 1) L h (Q h) (fun i hi => hr.len i (by omega))
    (fun i j hij hj => hr.norep i j hij (by omega))
    (fun i hi hh => by have := hQ (cfg i) ⟨i, by omega, rfl⟩; rw [hh] at this; exact this)

end Stab

-- ===== (was N6Ext.lean) =====
/-!
# n = 6 hand route, part 4a: T5 (right marker) with EXTRA unvisited configurations.

`QbR M n X hv s x` is the T5 per-cell predicate for a right-marker halt in state `X`
(cell 0: a left signature fits; cell 1: anything; cells 2..n-1: a right or left signature fits;
cell n: the entry does not move right into `X`; cell n+1: a right signature fits and `s ≠ X`).

`t5_ext`: for ANY family `E hv s x` of configurations proven unvisited (window `Vis`),
  t + a_X·2ⁿ + (n-2)2^(n-2)·W + Σ_hv Σ_s #{x : E hv s x ∧ QbR hv s x} ≤ n(n+1)2ⁿ + 1.
This is the plug for the hand counts (F1, F2, forward closure, sink trees depth 2):
only the part of `E` inside `QbR` gains (the rest is already counted by T5).
-/
namespace Stab
open DLBAParity DP017

/-- T5 per-cell predicate, right-marker halt in state `X`. -/
def QbR {q : Nat} (M : Machine q) (n X hv s x : Nat) : Bool :=
  if hv = 0 then sigL M (2 * s + bit x 0)
  else if hv = 1 then true
  else if hv < n then (sigR M (2 * s + bit x (hv - 2)) || sigL M (2 * s + bit x hv))
  else if hv = n then !intoR M X (2 * s + bit x (n - 1))
  else (sigR M (2 * s + bit x (n - 1)) && !decide (s = X))

theorem QbR_0 {q : Nat} (M : Machine q) (n X s x : Nat) : QbR M n X 0 s x = sigL M (2 * s + bit x 0) := by
  simp [QbR]
theorem QbR_1 {q : Nat} (M : Machine q) (n X s x : Nat) : QbR M n X 1 s x = true := by
  simp [QbR]
theorem QbR_mid {q : Nat} (M : Machine q) (n X hv s x : Nat) (h2 : 2 ≤ hv) (hn : hv < n) :
    QbR M n X hv s x = (sigR M (2 * s + bit x (hv - 2)) || sigL M (2 * s + bit x hv)) := by
  simp [QbR, show hv ≠ 0 by omega, show hv ≠ 1 by omega, hn]
theorem QbR_n {q : Nat} (M : Machine q) (n X s x : Nat) (hn : 2 ≤ n) :
    QbR M n X n s x = !intoR M X (2 * s + bit x (n - 1)) := by
  simp [QbR, show n ≠ 0 by omega, show n ≠ 1 by omega]
theorem QbR_n1 {q : Nat} (M : Machine q) (n X s x : Nat) (hn : 1 ≤ n) :
    QbR M n X (n + 1) s x = (sigR M (2 * s + bit x (n - 1)) && !decide (s = X)) := by
  unfold QbR
  rw [if_neg (show ¬ n + 1 = 0 by omega), if_neg (show ¬ n + 1 = 1 by omega),
    if_neg (show ¬ n + 1 < n by omega), if_neg (show ¬ n + 1 = n by omega)]

theorem cnt_split_and (A B : Nat → Bool) (m : Nat) :
    cnt (fun x => A x && !B x) m + cnt (fun x => B x && A x) m = cnt A m := by
  have := cnt_or (fun x => A x && !B x) (fun x => B x && A x)
    (fun k => by cases A k <;> cases B k <;> simp) m
  rw [this]
  apply cnt_ext; intro k _
  cases A k <;> cases B k <;> rfl

/-- Head count with an extra unvisited family `E`. -/
theorem head_count_E {q : Nat} (cfg : Nat → Config q) (T L hv : Nat) (Q E : Nat → Nat → Bool)
    (hlen : ∀ i, i < T → (cfg i).tape.length = L)
    (hinj : ∀ i j, i < j → j < T → cfg i ≠ cfg j)
    (hQ : ∀ i, i < T → (cfg i).head = hv → Q (cfg i).state.val (tapeNat (cfg i).tape) = true)
    (hE : ∀ i, i < T → (cfg i).head = hv → E (cfg i).state.val (tapeNat (cfg i).tape) = false) :
    cnt (fun i => decide ((cfg i).head = hv)) T + sumTo (fun s => cnt (fun x => E s x && Q s x) (2 ^ L)) q
      ≤ sumTo (fun s => cnt (Q s) (2 ^ L)) q := by
  have h1 := head_count cfg T L hv (fun s x => Q s x && !E s x) hlen hinj
    (fun i hi hh => by simp [hQ i hi hh, hE i hi hh])
  have h2 : sumTo (fun s => cnt (fun x => Q s x && !E s x) (2 ^ L)) q +
      sumTo (fun s => cnt (fun x => E s x && Q s x) (2 ^ L)) q = sumTo (fun s => cnt (Q s) (2 ^ L)) q := by
    rw [← sumTo_add]; exact sumTo_ext _ _ _ (fun s _ => cnt_split_and (Q s) (E s) _)
  omega

/-- **T5, right marker, with extra unvisited configurations.** -/
theorem t5_ext (n : Nat) (h : 0 < n) (hn : 3 ≤ n) (M : Machine n) (t : Nat)
    (hbal : Balanced M) (hh : HaltsAt M (bbStart n h) t)
    (hR : (cfgOf M (bbStart n h) t).head = n + 1) (E : Nat → Nat → Nat → Bool)
    (hE : ∀ c, Vis (cfgOf M (bbStart n h)) t c → E c.head c.state.val (tapeNat c.tape) = false) :
    t + pr (sigR M) (cfgOf M (bbStart n h) t).state.val * 2 ^ n + (n - 2) * 2 ^ (n - 2) * sumTo (Wq M) n +
      sumTo (fun hv => sumTo (fun s => cnt (fun x => E hv s x &&
        QbR M n (cfgOf M (bbStart n h) t).state.val hv s x) (2 ^ n)) n) (n + 2) ≤
      n * (n + 1) * 2 ^ n + 1 := by
  obtain ⟨h0, hstep, hstop, hvalid, hnorep⟩ :=
    run_facts M (bbStart n h) n ⟨by simp [bbStart], by simp [bbStart]⟩ t hh
  generalize cfgOf M (bbStart n h) = cfg at h0 hstep hstop hvalid hnorep hR hE ⊢
  have hlen : ∀ i, i ≤ t → (cfg i).tape.length = n := fun i hi => (hvalid i hi).1
  have hhd : ∀ i, i ≤ t → (cfg i).head ≤ n + 1 := fun i hi => (hvalid i hi).2
  have hc0 : (cfg 0).head = 1 := by rw [h0]; rfl
  have hall := bal_entries M hbal
  have htt := Nat.le_refl t
  -- the run halts on a marker
  have hmark : (cfg t).head = 0 ∨ (cfg t).head = n + 1 := by
    rcases Nat.eq_zero_or_pos (cfg t).head with e | e
    · exact Or.inl e
    · rcases Nat.lt_or_ge (cfg t).head (n + 1) with e2 | e2
      · exfalso
        obtain ⟨b, hb⟩ := exists_get (cfg t).tape ((cfg t).head - 1) (by rw [hlen t htt]; omega)
        have ha := hall (2 * (cfg t).state.val + b.val)
          (by have := (cfg t).state.isLt; have := b.isLt; omega)
        simp only [Bool.or_eq_true] at ha
        rcases ha with hr | hl
        · exact halt_not_R M (cfg t) b (by omega) (by rw [hlen t htt]; omega) hb
            (isRe_of M _ b hr) hstop
        · exact halt_not_L M (cfg t) b (by omega) hb (isLe_of M _ b hl) hstop
      · exact Or.inr (by have := hhd t htt; omega)
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with e | e
    · subst e; rcases hmark with hm | hm <;> omega
    · exact e
  have hprev : ∀ i, 1 ≤ i → i ≤ t → step M (cfg (i - 1)) = some (cfg i) := by
    intro i h1 hi
    have := hstep (i - 1) (by omega)
    rwa [show i - 1 + 1 = i by omega] at this
  have hmv : ∀ i, 1 ≤ i → i ≤ t →
      (cfg i).head = (cfg (i - 1)).head + 1 ∨ (cfg (i - 1)).head = (cfg i).head + 1 :=
    fun i h1 hi => step_moves M _ _ (hprev i h1 hi)
  have hpos : ∀ i, i ≤ t → (cfg i).head ≠ 1 → 1 ≤ i := by
    intro i _ hne
    rcases Nat.eq_zero_or_pos i with e | e
    · subst e; exact absurd hc0 hne
    · exact e
  -- visit facts
  have vL0 : ∀ i, i ≤ t → (cfg i).head = 0 →
      sigL M (2 * (cfg i).state.val + bit (tapeNat (cfg i).tape) 0) = true := by
    intro i hi hh0
    have h1 := hpos i hi (by omega)
    have hm := hmv i h1 hi
    exact arrive_L M (cfg (i - 1)) (cfg i) n 0 (hlen (i - 1) (by omega)) (hprev i h1 hi)
      (by omega) (by omega) hh0
  have vRn : ∀ i, i ≤ t → (cfg i).head = n + 1 →
      sigR M (2 * (cfg i).state.val + bit (tapeNat (cfg i).tape) (n - 1)) = true := by
    intro i hi hhn
    have h1 := hpos i hi (by omega)
    have hm := hmv i h1 hi
    have hb := hhd (i - 1) (by omega)
    exact arrive_R M (cfg (i - 1)) (cfg i) n n (hlen (i - 1) (by omega)) (hprev i h1 hi)
      (by omega) (by omega) (Nat.le_refl _) hhn
  have vMid : ∀ i, i ≤ t → 2 ≤ (cfg i).head → (cfg i).head < n →
      (sigR M (2 * (cfg i).state.val + bit (tapeNat (cfg i).tape) ((cfg i).head - 2)) ||
       sigL M (2 * (cfg i).state.val + bit (tapeNat (cfg i).tape) (cfg i).head)) = true := by
    intro i hi h2 hn'
    have h1 := hpos i hi (by omega)
    rcases hmv i h1 hi with e | e
    · have := arrive_R M (cfg (i - 1)) (cfg i) n ((cfg i).head - 1) (hlen (i - 1) (by omega))
        (hprev i h1 hi) (by omega) (by omega) (by omega) (by omega)
      rw [show (cfg i).head - 1 - 1 = (cfg i).head - 2 by omega] at this
      simp [this]
    · have := arrive_L M (cfg (i - 1)) (cfg i) n (cfg i).head (hlen (i - 1) (by omega))
        (hprev i h1 hi) (by omega) (by omega) rfl
      simp [this]
  have nX : ∀ i, i < t → (cfg i).head = (cfg t).head → (cfg i).state ≠ (cfg t).state := by
    intro i hi hh' hs
    have := marker_halt M (cfg t) (cfg i) hstop hs hh'
      (by rw [hlen i (by omega), hlen t htt]) (by rw [hlen t htt]; exact hmark)
    rw [hstep i hi] at this; simp at this
  -- counting by head position, over the times `i < t - 1`
  let T := t - 1
  let C : Nat → Nat := fun hv => cnt (fun i => decide ((cfg i).head = hv)) T
  have hlenT : ∀ i, i < T → (cfg i).tape.length = n := fun i hi => hlen i (by omega)
  have hinjT : ∀ i j, i < j → j < T → cfg i ≠ cfg j :=
    fun i j hij hj => hnorep i j hij (by omega)
  have hpart : sumTo C (n + 2) = T :=
    cnt_heads (fun i => (cfg i).head) (n + 2) T (fun i hi => by have := hhd i (by omega); omega)
  let v := 2 ^ (n - 2)
  let u := 2 ^ (n - 1)
  have hu : u = 2 * v := by
    show 2 ^ (n - 1) = 2 * 2 ^ (n - 2)
    rw [show n - 1 = n - 2 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h2n : 2 ^ n = 4 * v := by
    show 2 ^ n = 4 * 2 ^ (n - 2)
    rw [show n = n - 2 + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
    simp only [show n - 2 + 1 + 1 - 2 = n - 2 by omega]; omega
  let X := (cfg t).state
  have hlast := hprev t ht1 htt
  have h1' : (cfg (t - 1)).head = n := by have := hmv t ht1 htt; have := hhd (t - 1) (by omega); omega
  obtain ⟨b0, hb0⟩ := exists_get (cfg (t - 1)).tape (n - 1) (by rw [hlen (t - 1) (by omega)]; omega)
  obtain ⟨w, hδ⟩ := step_R_full M (cfg (t - 1)) (cfg t) b0 (by omega) (by rw [h1']; exact hb0)
    hlast (by omega)
  have hsigX := sigR_of M _ b0 _ w hδ
  let D : Nat → Nat := fun hv => sumTo (fun s => cnt (fun x => E hv s x && QbR M n X.val hv s x) (2 ^ n)) n
  let C' : Nat → Nat := fun hv => C hv + D hv
  have hEi : ∀ i, i < T → E (cfg i).head (cfg i).state.val (tapeNat (cfg i).tape) = false :=
    fun i hi => hE (cfg i) ⟨i, by omega, rfl⟩
  -- the T5 predicate holds on visited configurations
  have hQi : ∀ i, i < T → QbR M n X.val (cfg i).head (cfg i).state.val (tapeNat (cfg i).tape) = true := by
    intro i hi
    have hb := hhd i (by omega)
    by_cases e0 : (cfg i).head = 0
    · rw [e0, QbR_0]; exact vL0 i (by omega) e0
    by_cases e1 : (cfg i).head = 1
    · rw [e1, QbR_1]
    by_cases em : (cfg i).head < n
    · rw [QbR_mid M n X.val _ _ _ (by omega) em]; exact vMid i (by omega) (by omega) em
    by_cases en : (cfg i).head = n
    · rw [en, QbR_n M n X.val _ _ (by omega)]
      cases hI : intoR M X.val (2 * (cfg i).state.val + bit (tapeNat (cfg i).tape) (n - 1))
      · rfl
      · exfalso
        obtain ⟨b, hb⟩ := exists_get (cfg i).tape (n - 1) (by rw [hlen i (by omega)]; omega)
        rw [tapeNat_bit _ _ _ hb] at hI
        obtain ⟨q', w', hδ', hq'⟩ := intoR_step M _ b _ hI
        have hs := step_of_R M (cfg i) b q' w' (by omega) (by rw [hlen i (by omega)]; omega)
          (by rw [en]; exact hb) hδ'
        rw [hstep i (by omega)] at hs
        have e := Option.some.inj hs
        have := nX (i + 1) (by omega) (by rw [e, hR]; simp [en])
        exact this (by rw [e]; exact Fin.ext hq')
    · have e' : (cfg i).head = n + 1 := by omega
      rw [e', QbR_n1 M n X.val _ _ (by omega)]
      have h1 := vRn i (by omega) e'
      have h2 := nX i (by omega) (by rw [e', hR])
      have h3 : (cfg i).state.val ≠ X.val := fun e => h2 (Fin.ext e)
      simp [h1, h3]
  have hC' : ∀ hv, C' hv ≤ sumTo (fun s => cnt (QbR M n X.val hv s) (2 ^ n)) n := fun hv =>
    head_count_E cfg T n hv (QbR M n X.val hv) (E hv) hlenT hinjT
      (fun i hi hh' => by have := hQi i hi; rw [hh'] at this; exact this)
      (fun i hi hh' => by have := hEi i hi; rw [hh'] at this; exact this)
  let Mid := sumTo (fun s => 4 * v - Wq M s * v) n
  have hmidC : ∀ hv, 2 ≤ hv → hv < n → C' hv ≤ Mid := by
    intro hv h2 hvn
    calc C' hv ≤ _ := hC' hv
      _ = Mid := sumTo_ext _ _ _ (fun s _ => by
            have := cnt_mid M s n (hv - 2) hv (by omega) hvn
            change _ + Wq M s * v = 4 * v at this
            show _ = 4 * v - Wq M s * v
            rw [cnt_ext _ _ _ (fun x _ => QbR_mid M n X.val hv s x h2 hvn)]
            omega)
  have hMid : Mid + sumTo (Wq M) n * v = n * (4 * v) := by
    have e : sumTo (fun s => (4 * v - Wq M s * v) + Wq M s * v) n = sumTo (fun _ => 4 * v) n :=
      sumTo_ext _ _ _ (fun s _ => by have := Nat.mul_le_mul_right v (Wq_le M s); omega)
    show sumTo (fun s => 4 * v - Wq M s * v) n + _ = _
    rw [← sumTo_mul_right, ← sumTo_add, e, sumTo_const]
  have hsplit := sum_split2 C' n Mid (by omega) hmidC
  have hpart' : sumTo C' (n + 2) = T + sumTo D (n + 2) := by
    show sumTo (fun hv => C hv + D hv) (n + 2) = _
    rw [sumTo_add, hpart]
  have hnR : nR M = n := hbal.1
  have hnL : nL M = n := hbal.2
  have sR : sumTo (fun s => pr (sigR M) s * u) n = n * u := by
    rw [sumTo_mul_right, sum_pr]; have e : cnt (sigR M) (2 * n) = n := hnR; rw [e]
  have sL : sumTo (fun s => pr (sigL M) s * u) n = n * u := by
    rw [sumTo_mul_right, sum_pr]; have e : cnt (sigL M) (2 * n) = n := hnL; rw [e]
  have C0' : C' 0 ≤ n * u := by
    calc C' 0 ≤ _ := hC' 0
      _ = sumTo (fun s => pr (sigL M) s * u) n := sumTo_ext _ _ _ (fun s _ => by
            rw [cnt_ext _ _ _ (fun x _ => QbR_0 M n X.val s x)]
            exact cnt_sig1 _ s n 0 (by omega))
      _ = n * u := sL
  have C1' : C' 1 ≤ n * (2 * u) := by
    calc C' 1 ≤ _ := hC' 1
      _ = sumTo (fun _ => 2 * u) n := sumTo_ext _ _ _ (fun s _ => by
            rw [cnt_ext _ _ _ (fun x _ => QbR_1 M n X.val s x), cnt_const]
            show b2n true * 2 ^ n = 2 * 2 ^ (n - 1)
            rw [show n = n - 1 + 1 by omega, Nat.pow_succ]; simp [b2n]; omega)
      _ = n * (2 * u) := sumTo_const _ _
  have Cn1' : C' (n + 1) + pr (sigR M) X.val * u ≤ n * u := by
    calc C' (n + 1) + pr (sigR M) X.val * u ≤ sumTo (fun s => cnt (fun x => sigR M (2 * s + bit x (n - 1)) &&
          !decide (s = X.val)) (2 ^ n)) n + pr (sigR M) X.val * u := by
          apply Nat.add_le_add_right
          calc C' (n + 1) ≤ _ := hC' (n + 1)
            _ = _ := sumTo_ext _ _ _ (fun s _ => cnt_ext _ _ _ (fun x _ => QbR_n1 M n X.val s x (by omega)))
      _ ≤ sumTo (fun s => pr (sigR M) s * u) n := by
          apply sumTo_le_minus _ _ X.val _ n _ X.isLt
          · rw [cnt_sig1X _ _ _ n (n - 1) (by omega)]; simp
          · intro s _
            rw [cnt_sig1X _ _ _ n (n - 1) (by omega)]
            show _ ≤ _ * 2 ^ (n - 1)
            split <;> simp
      _ = n * u := sR
  have Cn' : C' n + pr (sigR M) X.val * u ≤ n * (2 * u) := by
    calc C' n + pr (sigR M) X.val * u ≤ sumTo (fun s => cnt (fun x => !intoR M X.val (2 * s + bit x (n - 1))) (2 ^ n)) n + pr (sigR M) X.val * u := by
          apply Nat.add_le_add_right
          calc C' n ≤ _ := hC' n
            _ = _ := sumTo_ext _ _ _ (fun s _ => cnt_ext _ _ _ (fun x _ => QbR_n M n X.val s x (by omega)))
      _ ≤ n * (2 * u) := by
          have k := sum_not1 (intoR M X.val) n (n - 1) (by omega)
          have hi : pr (sigR M) X.val ≤ sumTo (pr (intoR M X.val)) n := by
            rw [sum_pr]; exact into_geR M X.val
          have := Nat.mul_le_mul_right u hi
          change _ + _ * u = n * (2 * u) at k
          omega
  -- assembly
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hnm : n - 2 = m := by omega
  show t + pr (sigR M) X.val * 2 ^ n + (n - 2) * v * sumTo (Wq M) n + sumTo D (n + 2) ≤ n * (n + 1) * 2 ^ n + 1
  rw [h2n, hnm]
  have hends' : C' 0 + C' 1 + C' n + C' (n + 1) + pr (sigR M) X.val * (4 * v) ≤ 12 * n * v := by
    rw [hu] at C0' C1' Cn1' Cn'
    have e3 : pr (sigR M) X.val * (4 * v) = 2 * (pr (sigR M) X.val * (2 * v)) := by grind
    have e4 : n * (2 * (2 * v)) = 2 * (n * (2 * v)) := by grind
    have e5 : 12 * n * v = 6 * (n * (2 * v)) := by grind
    omega
  have hsplit' : T + sumTo D (n + 2) ≤ C' 0 + C' 1 + m * Mid + C' n + C' (n + 1) := by
    rw [hpart', hnm] at hsplit; exact hsplit
  have := t5_arithB (t + sumTo D (n + 2)) (T + sumTo D (n + 2)) n m Mid (sumTo (Wq M) n) v
    (C' 0) (C' 1) (C' n) (C' (n + 1)) _ hm (by omega) hsplit' hends' hMid
  omega

end Stab

-- ===== (was N6Bits.lean) =====
/-!
# n = 6 hand route, part 4b: counting tapes by a window of consecutive bits.

`cnt_window`: #{x < 2ⁿ : G(window of k bits at j)} = #{v < 2ᵏ : G v}·2^(n-k)  (j + k ≤ n);
`bit_window`: bit x (j+i) = bit (window) i;  `cnt_prod4`: product formula on 16 values.
-/
namespace Stab
open DLBAParity DP017

theorem cnt_div (F : Nat → Bool) (d : Nat) : ∀ N, cnt (fun x => F (x / d)) (d * N) = d * cnt F N := by
  intro N; induction N with
  | zero => simp [cnt]
  | succ N ih =>
    rw [Nat.mul_succ, cnt_add, ih]
    have : cnt (fun k => F ((d * N + k) / d)) d = b2n (F N) * d := by
      rcases Nat.eq_zero_or_pos d with h0 | hd
      · subst h0; simp [cnt]
      rw [← cnt_const]
      apply cnt_ext; intro k hk
      rw [show (d * N + k) / d = N by rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hk]; simp]
    rw [this]; simp only [cnt]; cases F N <;> simp [b2n, Nat.mul_comm, Nat.mul_add]

theorem cnt_mod (G : Nat → Bool) (m : Nat) : ∀ r, cnt (fun x => G (x % m)) (m * r) = cnt G m * r := by
  intro r; induction r with
  | zero => simp [cnt]
  | succ r ih =>
    rw [Nat.mul_succ, cnt_add, ih, Nat.mul_succ]
    congr 1
    apply cnt_ext; intro k hk
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

theorem cnt_window (G : Nat → Bool) (n j k : Nat) (h : j + k ≤ n) :
    cnt (fun x => G (x / 2 ^ j % 2 ^ k)) (2 ^ n) = cnt G (2 ^ k) * 2 ^ (n - k) := by
  have e : 2 ^ n = 2 ^ j * (2 ^ k * 2 ^ (n - j - k)) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [e, cnt_div (fun y => G (y % 2 ^ k)), cnt_mod]
  have : 2 ^ (n - k) = 2 ^ j * 2 ^ (n - j - k) := by rw [← Nat.pow_add]; congr 1; omega
  rw [this]; grind

theorem bit_window (x j k i : Nat) (hi : i < k) : bit x (j + i) = bit (x / 2 ^ j % 2 ^ k) i := by
  unfold bit
  have e1 : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e1, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have : 2 ∣ 2 ^ (k - i) := by
    obtain ⟨r, hr⟩ : ∃ r, k - i = r + 1 := ⟨k - i - 1, by omega⟩
    rw [hr, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
  rw [Nat.mod_mod_of_dvd _ this]

/-- `#{x : f₀(x_j) ∧ f₁(x_{j+1}) ∧ f₂(x_{j+2}) ∧ f₃(x_{j+3})} = Π (#fᵢ)·2^(n-4)`. -/
theorem cnt_prod4 (f0 f1 f2 f3 : Nat → Bool) (n j : Nat) (h : j + 4 ≤ n) :
    cnt (fun x => f0 (bit x j) && f1 (bit x (j + 1)) && f2 (bit x (j + 2)) && f3 (bit x (j + 3))) (2 ^ n) =
      (b2n (f0 0) + b2n (f0 1)) * (b2n (f1 0) + b2n (f1 1)) * (b2n (f2 0) + b2n (f2 1)) *
        (b2n (f3 0) + b2n (f3 1)) * 2 ^ (n - 4) := by
  have e : ∀ x, (f0 (bit x j) && f1 (bit x (j + 1)) && f2 (bit x (j + 2)) && f3 (bit x (j + 3))) =
      (fun v => f0 (bit v 0) && f1 (bit v 1) && f2 (bit v 2) && f3 (bit v 3)) (x / 2 ^ j % 2 ^ 4) := by
    intro x
    simp only
    rw [← bit_window x j 4 0 (by omega), ← bit_window x j 4 1 (by omega),
      ← bit_window x j 4 2 (by omega), ← bit_window x j 4 3 (by omega)]
    rfl
  rw [cnt_ext _ _ _ (fun x _ => e x),
    cnt_window (fun v => f0 (bit v 0) && f1 (bit v 1) && f2 (bit v 2) && f3 (bit v 3)) n j 4 h]
  congr 1
  simp only [show (2 : Nat) ^ 4 = 16 by rfl, cnt, bit, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow,
    Nat.pow_zero, Nat.div_one]
  have hb : ∀ b : Bool, (if b = true then 1 else 0) = b2n b := by intro b; cases b <;> rfl
  simp only [hb]
  generalize f0 0 = a0; generalize f0 1 = a1; generalize f1 0 = b0; generalize f1 1 = b1
  generalize f2 0 = c0; generalize f2 1 = c1; generalize f3 0 = d0; generalize f3 1 = d1
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c0 <;> cases c1 <;>
    cases d0 <;> cases d1 <;> rfl

end Stab
