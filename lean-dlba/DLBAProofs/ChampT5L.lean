import DLBAProofs.ChampStab

/-!
# T4 for any tape length L (item 3 of champ/REPORT.md §9)

`UStab` is a verbatim copy of the cloud file th/lean_stab/StabT2T5.lean (= the first part of upstream
`DLBAProofs/StabT4.lean`): there `t1_gen` is L-general, `t2`/`t5_gen` are stated for `bbStart n` (L = n).
Here: `t5_genL` (the balanced count A5 on a tape of L cells), `t2L` (A2), `sumW_odd` (S ≥ 1/4 for odd n),
and `t4L` : odd n, L ≥ 3, every halting run from `bbStartL n L` has 4t ≤ ((4n-1)L + 4n-2)·2^L + 4.
-/
namespace ChampStab
open DLBAParity DP017

theorem t5_arithL (t T n L m Mid SW v C0 C1 Cn Cn1 : Nat) (hm : L = m + 2) (hT : t = T + 1)
    (hsplit : T ≤ C0 + C1 + m * Mid + Cn + Cn1)
    (hends : C0 + C1 + Cn + Cn1 + 4 * v ≤ 12 * n * v)
    (hMid : Mid + SW * v = n * (4 * v)) :
    t + 4 * v + m * v * SW ≤ n * (L + 1) * (4 * v) + 1 := by
  subst hm hT
  have h1 : m * Mid + m * (SW * v) = m * (n * (4 * v)) := by rw [← Nat.mul_add, hMid]
  have e1 : m * v * SW = m * (SW * v) := by grind
  have e2 : n * (m + 2 + 1) * (4 * v) = m * (n * (4 * v)) + 12 * n * v := by grind
  omega

/-- **A5 on a tape of `L` cells.**  A balanced `n`-state table, `L ≥ 3`, from `bbStartL n L`:
`t ≤ n(L+1)2^L - (L-2)·2^(L-2)·Σ_q (2-a_q)(2-b_q) - 2^L + 1`. -/
theorem t5_genL (n L : Nat) (h : 0 < n) (hn : 3 ≤ L) (M : Machine n) (t : Nat)
    (hbal : Balanced M) (hh : HaltsAt M (bbStartL n L h) t) :
    t + 2 ^ L + (L - 2) * 2 ^ (L - 2) * sumTo (Wq M) n ≤ n * (L + 1) * 2 ^ L + 1 := by
  obtain ⟨h0, hstep, hstop, hvalid, hnorep⟩ :=
    run_facts M (bbStartL n L h) L ⟨by simp [bbStartL], by simp [bbStartL]⟩ t hh
  generalize cfgOf M (bbStartL n L h) = cfg at h0 hstep hstop hvalid hnorep
  have hlen : ∀ i, i ≤ t → (cfg i).tape.length = L := fun i hi => (hvalid i hi).1
  have hhd : ∀ i, i ≤ t → (cfg i).head ≤ L + 1 := fun i hi => (hvalid i hi).2
  have hc0 : (cfg 0).head = 1 := by rw [h0]; rfl
  have hall := bal_entries M hbal
  have htt := Nat.le_refl t
  -- the run halts on a marker
  have hmark : (cfg t).head = 0 ∨ (cfg t).head = L + 1 := by
    rcases Nat.eq_zero_or_pos (cfg t).head with e | e
    · exact Or.inl e
    · rcases Nat.lt_or_ge (cfg t).head (L + 1) with e2 | e2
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
    exact arrive_L M (cfg (i - 1)) (cfg i) L 0 (hlen (i - 1) (by omega)) (hprev i h1 hi)
      (by omega) (by omega) hh0
  have vRn : ∀ i, i ≤ t → (cfg i).head = L + 1 →
      sigR M (2 * (cfg i).state.val + bit (tapeNat (cfg i).tape) (L - 1)) = true := by
    intro i hi hhn
    have h1 := hpos i hi (by omega)
    have hm := hmv i h1 hi
    have hb := hhd (i - 1) (by omega)
    exact arrive_R M (cfg (i - 1)) (cfg i) L L (hlen (i - 1) (by omega)) (hprev i h1 hi)
      (by omega) (by omega) (Nat.le_refl _) hhn
  have vMid : ∀ i, i ≤ t → 2 ≤ (cfg i).head → (cfg i).head < L →
      (sigR M (2 * (cfg i).state.val + bit (tapeNat (cfg i).tape) ((cfg i).head - 2)) ||
       sigL M (2 * (cfg i).state.val + bit (tapeNat (cfg i).tape) (cfg i).head)) = true := by
    intro i hi h2 hn'
    have h1 := hpos i hi (by omega)
    rcases hmv i h1 hi with e | e
    · have := arrive_R M (cfg (i - 1)) (cfg i) L ((cfg i).head - 1) (hlen (i - 1) (by omega))
        (hprev i h1 hi) (by omega) (by omega) (by omega) (by omega)
      rw [show (cfg i).head - 1 - 1 = (cfg i).head - 2 by omega] at this
      simp [this]
    · have := arrive_L M (cfg (i - 1)) (cfg i) L (cfg i).head (hlen (i - 1) (by omega))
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
  have hlenT : ∀ i, i < T → (cfg i).tape.length = L := fun i hi => hlen i (by omega)
  have hinjT : ∀ i j, i < j → j < T → cfg i ≠ cfg j :=
    fun i j hij hj => hnorep i j hij (by omega)
  have hpart : sumTo C (L + 2) = T :=
    cnt_heads (fun i => (cfg i).head) (L + 2) T (fun i hi => by have := hhd i (by omega); omega)
  let v := 2 ^ (L - 2)
  let u := 2 ^ (L - 1)
  have hu : u = 2 * v := by
    show 2 ^ (L - 1) = 2 * 2 ^ (L - 2)
    rw [show L - 1 = L - 2 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have h2n : 2 ^ L = 4 * v := by
    show 2 ^ L = 4 * 2 ^ (L - 2)
    rw [show L = L - 2 + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]
    simp only [show L - 2 + 1 + 1 - 2 = L - 2 by omega]; omega
  let Mid := sumTo (fun s => 4 * v - Wq M s * v) n
  have hmidC : ∀ hv, 2 ≤ hv → hv < L → C hv ≤ Mid := by
    intro hv h2 hvn
    calc C hv ≤ sumTo (fun s => cnt (fun x => sigR M (2 * s + bit x (hv - 2)) ||
          sigL M (2 * s + bit x hv)) (2 ^ L)) n :=
          head_count cfg T L hv _ hlenT hinjT (fun i hi hh' => by
            have := vMid i (by omega) (by omega) (by omega)
            rw [hh'] at this; exact this)
      _ = Mid := sumTo_ext _ _ _ (fun s _ => by
            have := cnt_mid M s L (hv - 2) hv (by omega) hvn
            change _ + Wq M s * v = 4 * v at this
            show _ = 4 * v - Wq M s * v; omega)
  have hMid : Mid + sumTo (Wq M) n * v = n * (4 * v) := by
    have e : sumTo (fun s => (4 * v - Wq M s * v) + Wq M s * v) n = sumTo (fun _ => 4 * v) n :=
      sumTo_ext _ _ _ (fun s _ => by have := Nat.mul_le_mul_right v (Wq_le M s); omega)
    show sumTo (fun s => 4 * v - Wq M s * v) n + _ = _
    rw [← sumTo_mul_right, ← sumTo_add, e, sumTo_const]
  have hsplit := sum_split2 C L Mid (by omega) hmidC
  -- generic bounds at the four end cells
  have hnR : nR M = n := hbal.1
  have hnL : nL M = n := hbal.2
  have sR : sumTo (fun s => pr (sigR M) s * u) n = n * u := by
    rw [sumTo_mul_right, sum_pr]; have e : cnt (sigR M) (2 * n) = n := hnR; rw [e]
  have sL : sumTo (fun s => pr (sigL M) s * u) n = n * u := by
    rw [sumTo_mul_right, sum_pr]; have e : cnt (sigL M) (2 * n) = n := hnL; rw [e]
  have sT : sumTo (fun s => cnt (fun _ => true) (2 ^ L)) n = n * (2 * u) := by
    rw [sumTo_ext _ (fun _ => 2 * u) _ (fun s _ => by rw [cnt_const]; simp [b2n]; omega),
      sumTo_const]
  have C0b : C 0 ≤ n * u := by
    calc C 0 ≤ sumTo (fun s => cnt (fun x => sigL M (2 * s + bit x 0)) (2 ^ L)) n :=
          head_count cfg T L 0 _ hlenT hinjT (fun i hi hh' => vL0 i (by omega) hh')
      _ = sumTo (fun s => pr (sigL M) s * u) n :=
          sumTo_ext _ _ _ (fun s _ => cnt_sig1 _ s L 0 (by omega))
      _ = n * u := sL
  have Cn1b : C (L + 1) ≤ n * u := by
    calc C (L + 1) ≤ sumTo (fun s => cnt (fun x => sigR M (2 * s + bit x (L - 1))) (2 ^ L)) n :=
          head_count cfg T L (L + 1) _ hlenT hinjT (fun i hi hh' => vRn i (by omega) hh')
      _ = sumTo (fun s => pr (sigR M) s * u) n :=
          sumTo_ext _ _ _ (fun s _ => cnt_sig1 _ s L (L - 1) (by omega))
      _ = n * u := sR
  have C1b : C 1 ≤ n * (2 * u) := by
    calc C 1 ≤ sumTo (fun s => cnt (fun _ => true) (2 ^ L)) n :=
          head_count cfg T L 1 (fun _ _ => true) hlenT hinjT (fun _ _ _ => rfl)
      _ = _ := sT
  have Cnb : C L ≤ n * (2 * u) := by
    calc C L ≤ sumTo (fun s => cnt (fun _ => true) (2 ^ L)) n :=
          head_count cfg T L L (fun _ _ => true) hlenT hinjT (fun _ _ _ => rfl)
      _ = _ := sT
  -- the halting side
  have hends : C 0 + C 1 + C L + C (L + 1) + 2 * u ≤ 6 * n * u := by
    have hlast := hprev t ht1 htt
    have hmt := hmv t ht1 htt
    have hb' := hhd (t - 1) (by omega)
    let X := (cfg t).state
    rcases hmark with hL | hR
    · -- left marker
      have h1 : (cfg (t - 1)).head = 1 := by omega
      obtain ⟨b0, hb0⟩ := exists_get (cfg (t - 1)).tape 0 (by rw [hlen (t - 1) (by omega)]; omega)
      obtain ⟨w, hδ⟩ := step_L_full M (cfg (t - 1)) (cfg t) b0 (by omega) (by rw [h1]; exact hb0)
        hlast (by omega)
      have hsigX := sigL_of M _ b0 _ w hδ
      have hintoX := intoL_of M _ b0 _ w hδ
      have C0' : C 0 + u ≤ n * u := by
        calc C 0 + u ≤ sumTo (fun s => cnt (fun x => sigL M (2 * s + bit x 0) &&
              !decide (s = X.val)) (2 ^ L)) n + u := by
              apply Nat.add_le_add_right
              apply head_count cfg T L 0 _ hlenT hinjT
              intro i hi hh'
              have h1 := vL0 i (by omega) hh'
              have h2 := nX i (by omega) (by rw [hh', hL])
              have h3 : (cfg i).state.val ≠ X.val := fun e => h2 (Fin.ext e)
              simp [h1, h3]
          _ ≤ sumTo (fun s => pr (sigL M) s * u) n := by
              apply sumTo_le_minus _ _ X.val u n _ X.isLt
              · rw [cnt_sig1X _ _ _ L 0 (by omega)]; simp
                have := pr_pos (sigL M) X.val w.val w.isLt hsigX
                have := Nat.mul_le_mul_right u this; omega
              · intro s _
                rw [cnt_sig1X _ _ _ L 0 (by omega)]
                show _ ≤ _ * 2 ^ (L - 1)
                split <;> simp
          _ = n * u := sL
      have C1' : C 1 + u ≤ n * (2 * u) := by
        calc C 1 + u ≤ sumTo (fun s => cnt (fun x => !intoL M X.val (2 * s + bit x 0)) (2 ^ L)) n + u := by
              apply Nat.add_le_add_right
              apply head_count cfg T L 1 _ hlenT hinjT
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
          _ ≤ sumTo (fun _ => 2 * u) n := by
              apply sumTo_le_minus _ _ (cfg (t - 1)).state.val u n _ (cfg (t - 1)).state.isLt
              · have := cnt_not1 (intoL M X.val) (cfg (t - 1)).state.val L 0 (by omega)
                change _ + _ * u = 2 * u at this
                have := pr_pos (intoL M X.val) _ b0.val b0.isLt hintoX
                have := Nat.mul_le_mul_right u this; omega
              · intro s _
                have := cnt_not1 (intoL M X.val) s L 0 (by omega)
                change _ + _ * u = 2 * u at this; omega
          _ = n * (2 * u) := sumTo_const _ _
      have e1 : n * (2 * u) = 2 * (n * u) := Nat.mul_left_comm _ _ _
      have e2 : 6 * n * u = 6 * (n * u) := Nat.mul_assoc _ _ _
      omega
    · -- right marker
      have h1 : (cfg (t - 1)).head = L := by omega
      obtain ⟨b0, hb0⟩ := exists_get (cfg (t - 1)).tape (L - 1) (by rw [hlen (t - 1) (by omega)]; omega)
      obtain ⟨w, hδ⟩ := step_R_full M (cfg (t - 1)) (cfg t) b0 (by omega) (by rw [h1]; exact hb0)
        hlast (by omega)
      have hsigX := sigR_of M _ b0 _ w hδ
      have hintoX := intoR_of M _ b0 _ w hδ
      have Cn1' : C (L + 1) + u ≤ n * u := by
        calc C (L + 1) + u ≤ sumTo (fun s => cnt (fun x => sigR M (2 * s + bit x (L - 1)) &&
              !decide (s = X.val)) (2 ^ L)) n + u := by
              apply Nat.add_le_add_right
              apply head_count cfg T L (L + 1) _ hlenT hinjT
              intro i hi hh'
              have h1 := vRn i (by omega) hh'
              have h2 := nX i (by omega) (by rw [hh', hR])
              have h3 : (cfg i).state.val ≠ X.val := fun e => h2 (Fin.ext e)
              simp [h1, h3]
          _ ≤ sumTo (fun s => pr (sigR M) s * u) n := by
              apply sumTo_le_minus _ _ X.val u n _ X.isLt
              · rw [cnt_sig1X _ _ _ L (L - 1) (by omega)]; simp
                have := pr_pos (sigR M) X.val w.val w.isLt hsigX
                have := Nat.mul_le_mul_right u this; omega
              · intro s _
                rw [cnt_sig1X _ _ _ L (L - 1) (by omega)]
                show _ ≤ _ * 2 ^ (L - 1)
                split <;> simp
          _ = n * u := sR
      have Cn' : C L + u ≤ n * (2 * u) := by
        calc C L + u ≤ sumTo (fun s => cnt (fun x => !intoR M X.val (2 * s + bit x (L - 1))) (2 ^ L)) n + u := by
              apply Nat.add_le_add_right
              apply head_count cfg T L L _ hlenT hinjT
              intro i hi hh'
              cases hI : intoR M X.val (2 * (cfg i).state.val + bit (tapeNat (cfg i).tape) (L - 1))
              · rfl
              · exfalso
                obtain ⟨b, hb⟩ := exists_get (cfg i).tape (L - 1) (by rw [hlen i (by omega)]; omega)
                rw [tapeNat_bit _ _ _ hb] at hI
                obtain ⟨q', w', hδ', hq'⟩ := intoR_step M _ b _ hI
                have hs := step_of_R M (cfg i) b q' w' (by omega) (by rw [hlen i (by omega)]; omega)
                  (by rw [hh']; exact hb) hδ'
                rw [hstep i (by omega)] at hs
                have e := Option.some.inj hs
                have := nX (i + 1) (by omega) (by rw [e, hR]; simp [hh'])
                exact this (by rw [e]; exact Fin.ext hq')
          _ ≤ sumTo (fun _ => 2 * u) n := by
              apply sumTo_le_minus _ _ (cfg (t - 1)).state.val u n _ (cfg (t - 1)).state.isLt
              · have := cnt_not1 (intoR M X.val) (cfg (t - 1)).state.val L (L - 1) (by omega)
                change _ + _ * u = 2 * u at this
                have := pr_pos (intoR M X.val) _ b0.val b0.isLt hintoX
                have := Nat.mul_le_mul_right u this; omega
              · intro s _
                have := cnt_not1 (intoR M X.val) s L (L - 1) (by omega)
                change _ + _ * u = 2 * u at this; omega
          _ = n * (2 * u) := sumTo_const _ _
      have e1 : n * (2 * u) = 2 * (n * u) := Nat.mul_left_comm _ _ _
      have e2 : 6 * n * u = 6 * (n * u) := Nat.mul_assoc _ _ _
      omega
  -- assembly
  obtain ⟨m, hm⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  have hnm : L - 2 = m := by omega
  show t + 2 ^ L + (L - 2) * v * sumTo (Wq M) n ≤ n * (L + 1) * 2 ^ L + 1
  rw [h2n, hnm]
  have hends' : C 0 + C 1 + C L + C (L + 1) + 4 * v ≤ 12 * n * v := by
    rw [hu] at hends; have := hends; grind
  have hsplit' : T ≤ C 0 + C 1 + m * Mid + C L + C (L + 1) := by
    rw [hpart, hnm] at hsplit; exact hsplit
  exact t5_arithL t T n L m Mid (sumTo (Wq M) n) v (C 0) (C 1) (C L) (C (L + 1)) hm
    (by omega) hsplit' hends' hMid

/-- **A2 on a tape of `L` cells.** Not balanced ⇒ `t ≤ ((n-1)L + n + 1)·2^L + L - 1`. -/
theorem t2L (n L : Nat) (h : 0 < n) (hL : 1 ≤ L) (M : Machine n) (t : Nat)
    (hnb : ¬ Balanced M) (hh : HaltsAt M (bbStartL n L h) t) :
    t + 2 ^ L ≤ ((n - 1) * L + n + 2) * 2 ^ L + L - 1 := by
  have ht := t1_gen M (bbStartL n L h) L hL (by simp [bbStartL]) rfl t hh
  have hAB := nR_nL_le M
  have hmin : min (nR M) (nL M) + 1 ≤ n := by
    simp only [Balanced] at hnb
    rcases Nat.le_total (nR M) (nL M) with hab | hab
    · rw [Nat.min_eq_left hab]; omega
    · rw [Nat.min_eq_right hab]; omega
  generalize nR M = A at hAB ht hmin
  generalize nL M = B at hAB ht hmin
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at ht ⊢
  generalize hu : 2 ^ m = u at ht
  have hpow : 2 ^ (m + 1) = 2 * u := by rw [Nat.pow_succ, hu, Nat.mul_comm]
  rw [hpow]
  have k1 : (A + B) * u ≤ (2 * k + 2) * u := Nat.mul_le_mul_right _ (by omega)
  have k2 : m * (2 * min A B * u + 1) ≤ m * (2 * k * u + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (by omega))) _)
  have e1 : 2 * B * u + 2 * A * u = 2 * ((A + B) * u) := by grind
  have e2 : (k * (m + 1) + (k + 1) + 2) * (2 * u) =
      2 * ((2 * k + 2) * u) + m * (2 * k * u) + 2 * u := by grind
  have e3 : m * (2 * k * u + 1) = m * (2 * k * u) + m := by grind
  omega

/-- `S ≥ 1/4` for odd `n`: `Σ a = Σ b = n` odd, all `a_s, b_s ≤ 2` ⇒ `Σ (2-a_s)(2-b_s) ≥ 1`. -/
theorem sumW_odd (a b : Nat → Nat) (n : Nat) (ha : ∀ s, s < n → a s ≤ 2) (hb : ∀ s, s < n → b s ≤ 2)
    (hA : sumTo a n = n) (hB : sumTo b n = n) (hodd : n % 2 = 1) :
    1 ≤ sumTo (fun s => (2 - a s) * (2 - b s)) n := by
  by_cases hex : ∃ s, s < n ∧ a s + b s ≤ 1
  · obtain ⟨s, hs, hab⟩ := hex
    have := sumTo_term (fun s => (2 - a s) * (2 - b s)) s n hs
    have h2 : 2 ≤ (2 - a s) * (2 - b s) := by
      rcases (by omega : (a s = 0 ∧ b s = 0) ∨ (a s = 1 ∧ b s = 0) ∨ (a s = 0 ∧ b s = 1)) with
        ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2]
    omega
  · have hge : ∀ s, s < n → 2 ≤ a s + b s := by
      intro s hs
      rcases Nat.lt_or_ge (a s + b s) 2 with h | h
      · exact absurd ⟨s, hs, by omega⟩ hex
      · exact h
    have hsum : sumTo (fun s => a s + b s) n ≤ 2 * n := by rw [sumTo_add]; omega
    have h2 := sumTo_all2 (fun s => a s + b s) n hge hsum
    have hpar : ∀ s, s < n → ((2 - a s) * (2 - b s)) % 2 = a s % 2 := by
      intro s hs
      have := h2 s hs; have := ha s hs
      rcases (by omega : a s = 0 ∨ a s = 1 ∨ a s = 2) with e | e | e <;>
        simp [e, show b s = 2 - a s by omega]
    have hm := sumTo_mod2 _ a n hpar
    omega

/-- **T4 (any L).** Odd `n`, `L ≥ 3`: every halting run from `bbStartL n L` satisfies
`t ≤ ((n - 1/4)L + n - 1/2)·2^L + 1`, i.e. `4t ≤ ((4n-1)L + 4n-2)·2^L + 4`. -/
theorem t4L (n L : Nat) (h : 0 < n) (hodd : n % 2 = 1) (hL : 3 ≤ L) (M : Machine n) (t : Nat)
    (hh : HaltsAt M (bbStartL n L h) t) :
    4 * t ≤ ((4 * n - 1) * L + 4 * n - 2) * 2 ^ L + 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  have hv : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  by_cases hbal : Balanced M
  · have hg := t5_genL n (m + 2) h hL M t hbal hh
    have hW : 1 ≤ sumTo (Wq M) n :=
      sumW_odd (pr (sigR M)) (pr (sigL M)) n (fun s _ => pr_le _ s) (fun s _ => pr_le _ s)
        (by rw [sum_pr]; exact hbal.1) (by rw [sum_pr]; exact hbal.2) hodd
    simp only [Nat.add_sub_cancel] at hg
    rw [hv] at hg ⊢
    generalize 2 ^ m = v at hg ⊢
    generalize sumTo (Wq M) n = W at hg hW
    have k1 : m * v * 1 ≤ m * v * W := Nat.mul_le_mul_left _ hW
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have e1 : (k + 1) * (m + 2 + 1) * (4 * v) = 4 * (k * m * v) + 4 * (m * v) + 12 * (k * v) + 12 * v := by
      grind
    have e0 : (4 * (k + 1) - 1) * (m + 2) + 4 * (k + 1) - 2 = (4 * k + 3) * (m + 2) + 4 * k + 2 := by
      rw [show 4 * (k + 1) - 1 = 4 * k + 3 by omega]; omega
    rw [e0]
    have e2 : ((4 * k + 3) * (m + 2) + 4 * k + 2) * (4 * v) =
        16 * (k * m * v) + 12 * (m * v) + 48 * (k * v) + 32 * v := by grind
    omega
  · have hg := t2L n (m + 2) h (by omega) M t hbal hh
    rw [hv] at hg ⊢
    have hp : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    generalize 2 ^ m = v at hg hp ⊢
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have e1 : (k * (m + 2) + (k + 1) + 2) * (4 * v) = 4 * (k * m * v) + 12 * (k * v) + 12 * v := by grind
    have e0 : (4 * (k + 1) - 1) * (m + 2) + 4 * (k + 1) - 2 = (4 * k + 3) * (m + 2) + 4 * k + 2 := by
      rw [show 4 * (k + 1) - 1 = 4 * k + 3 by omega]; omega
    rw [e0]
    have e2 : ((4 * k + 3) * (m + 2) + 4 * k + 2) * (4 * v) =
        16 * (k * m * v) + 12 * (m * v) + 48 * (k * v) + 32 * v := by grind
    simp only [Nat.add_sub_cancel] at hg
    have k3 : m * 1 ≤ m * v := Nat.mul_le_mul_left _ (by omega)
    omega

end ChampStab
