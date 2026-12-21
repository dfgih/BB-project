import DLBAProofs.N6Fam
import DLBAProofs.EvenBB
import DLBAProofs.BB2

-- ===== (was N6Cls3a.lean) =====
/-!
# n = 6 hand route, part 6b: the cls3 families FW and D2 (../n6cls23 Lemmas 5, 7).

* `pr1_char`: a state with one signature `p` in a direction: `f (2s+c) = decide (c = p)`.
* `FWf Q r xx p`: `(Q, k, u)`, `k ∈ {3,4}`, `u_{k-2} ≠ p`, `u_{k-1} = r`, `u_k ≠ p`, `u_{k+1} = xx`
  (bit indices k-3 … k): both predecessors are P-sources (`fw_unvis`), 8 configurations (`fw_cnt`).
* `D2f s0 b4 b5 h2 s2 x2`: `(s0, 5, x)` with `x_4 = b4`, `x_5 = b5`, minus the one configuration
  `(h2, s2, x2)` (= `cfg (t-2)`): unvisited when two right moves lead to the halt (`d2_unvis`).
* `b2n5_le1`: pairwise disjoint ⟹ at most one of five.
-/
namespace Stab
open DLBAParity DP017

theorem pr1_char (f : Nat → Bool) (s : Nat) (h : pr f s = 1) :
    ∃ p, p < 2 ∧ ∀ c, c < 2 → f (2 * s + c) = decide (c = p) := by
  unfold pr b2n at h
  cases h0 : f (2 * s) <;> cases h1 : f (2 * s + 1) <;> simp [h0, h1] at h
  · refine ⟨1, by omega, fun c hc => ?_⟩
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp [h0, h1]
  · refine ⟨0, by omega, fun c hc => ?_⟩
    rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp [h0, h1]

def FWf (Q r xx p : Nat) (hv s x : Nat) : Bool :=
  decide (s = Q) && (decide (hv = 3) || decide (hv = 4)) &&
  (decide (bit x (hv - 3) ≠ p) && decide (bit x (hv - 2) = r) && decide (bit x (hv - 1) ≠ p) &&
    decide (bit x hv = xx))

def D2f (s0 b4 b5 h2 s2 x2 : Nat) (hv s x : Nat) : Bool :=
  decide (hv = 5) && decide (s = s0) && decide (bit x 4 = b4) && decide (bit x 5 = b5) &&
    !decide (hv = h2 ∧ s = s2 ∧ x = x2)

theorem b2n5_le1 (f1 f2 f3 f4 f5 : Bool)
    (d12 : ¬ (f1 = true ∧ f2 = true)) (d13 : ¬ (f1 = true ∧ f3 = true)) (d14 : ¬ (f1 = true ∧ f4 = true))
    (d15 : ¬ (f1 = true ∧ f5 = true)) (d23 : ¬ (f2 = true ∧ f3 = true)) (d24 : ¬ (f2 = true ∧ f4 = true))
    (d25 : ¬ (f2 = true ∧ f5 = true)) (d34 : ¬ (f3 = true ∧ f4 = true)) (d35 : ¬ (f3 = true ∧ f5 = true))
    (d45 : ¬ (f4 = true ∧ f5 = true)) :
    b2n f1 + b2n f2 + b2n f3 + b2n f4 + b2n f5 ≤ 1 := by
  revert d12 d13 d14 d15 d23 d24 d25 d34 d35 d45
  cases f1 <;> cases f2 <;> cases f3 <;> cases f4 <;> cases f5 <;> simp [b2n]

/-- A P-configuration on cells 2..5 whose right-arrival bit is not `p` is a source. -/
theorem psrc_unvis {M : Machine 6} {cfg : Nat → Config 6} {t : Nat} (hr : RunL M cfg t 6)
    (h0 : (cfg 0).head ≤ 1 ∨ 6 ≤ (cfg 0).head) (P p : Nat)
    (hRP : ∀ c, c < 2 → sigR M (2 * P + c) = decide (c = p)) (hLP : ∀ c, c < 2 → sigL M (2 * P + c) = false)
    (y : Config 6) (hyP : y.state.val = P) (h2 : 2 ≤ y.head) (h5 : y.head ≤ 5)
    (hb : bit (tapeNat y.tape) (y.head - 2) ≠ p) : ¬ Vis cfg t y := by
  apply source_unvis hr h0 y h2 (by omega)
  · rw [hyP, hRP _ (bit_lt _ _)]; simp [hb]
  · rw [hyP, hLP _ (bit_lt _ _)]

theorem fw_unvis {M : Machine 6} {cfg : Nat → Config 6} {t : Nat} (hbal : Balanced M)
    (hr : RunL M cfg t 6) (h0 : (cfg 0).head ≤ 1 ∨ 6 ≤ (cfg 0).head)
    (pP pQ : Fin 6) (p r : Nat) (b1 b2 xx : Fin 2) (hpr : r < 2)
    (hRP : ∀ c, c < 2 → sigR M (2 * pP.val + c) = decide (c = p))
    (hLP : ∀ c, c < 2 → sigL M (2 * pP.val + c) = false)
    (hδ1 : M.δ pP (.work b1) = some (pQ, .work ⟨r, hpr⟩, .R))
    (hδ2 : M.δ pP (.work b2) = some (pQ, .work xx, .L))
    (c : Config 6) (hcl : c.tape.length = 6)
    (hF : FWf pQ.val r xx.val p c.head c.state.val (tapeNat c.tape) = true) : ¬ Vis cfg t c := by
  simp only [FWf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hF
  obtain ⟨⟨hs, hk⟩, ⟨⟨⟨hb0, hbr⟩, hb2⟩, hbx⟩⟩ := hF
  have hk' : c.head = 3 ∨ c.head = 4 := hk
  apply unvis_allpred hr c (fun e => by rw [← e] at h0; omega)
  intro y hy hvy
  obtain ⟨hyl, hyh⟩ := vis_valid hr y hvy
  rcases step_moves M y c hy with e | e
  · obtain ⟨b', w', hb', hδ', ht⟩ := stepR_shape M y c (by omega) (by omega) hy e
    have hw' : w'.val = r := by
      have := bit_set_eq y.tape (y.head - 1) w' (by omega)
      rw [← ht, show y.head - 1 = c.head - 2 by omega, hbr] at this; exact this.symm
    have hww : w' = ⟨r, hpr⟩ := Fin.ext hw'
    subst hww
    have r1 := resR_of M y.state b' c.state _ hδ'
    have r2 := resR_of M pP b1 pQ _ hδ1
    rw [show c.state = pQ from Fin.ext hs] at r1
    have he := resR_inj M hbal _ _ _ (by have := y.state.isLt; have := b'.isLt; omega)
      (by have := pP.isLt; have := b1.isLt; omega) r1 r2
    have hyp : y.state.val = pP.val := by have := b1.isLt; have := b'.isLt; omega
    refine psrc_unvis hr h0 pP.val p hRP hLP y hyp (by omega) (by omega) ?_ hvy
    have e := bit_set_ne y.tape (y.head - 1) (y.head - 2) ⟨r, hpr⟩ (by omega) (by omega)
    rw [← ht] at e
    rw [← e, show y.head - 2 = c.head - 3 by omega]; exact hb0
  · obtain ⟨b', w', hb', hδ', ht⟩ := stepL_shape M y c (by omega) (by omega) hy (by omega)
    have hw' : w'.val = xx.val := by
      have := bit_set_eq y.tape (y.head - 1) w' (by omega)
      rw [← ht, show y.head - 1 = c.head by omega, hbx] at this; exact this.symm
    have hww : w' = xx := Fin.ext hw'
    subst hww
    have r1 := resL_of M y.state b' c.state _ hδ'
    have r2 := resL_of M pP b2 pQ _ hδ2
    rw [show c.state = pQ from Fin.ext hs] at r1
    have he := resL_inj M hbal _ _ _ (by have := y.state.isLt; have := b'.isLt; omega)
      (by have := pP.isLt; have := b2.isLt; omega) r1 r2
    have hyp : y.state.val = pP.val := by have := b2.isLt; have := b'.isLt; omega
    refine psrc_unvis hr h0 pP.val p hRP hLP y hyp (by omega) (by omega) ?_ hvy
    have e := bit_set_ne y.tape (y.head - 1) (y.head - 2) w' (by omega) (by omega)
    rw [← ht] at e
    rw [← e, show y.head - 2 = c.head - 1 by omega]; exact hb2

theorem b2n_ne (p : Nat) (hp : p < 2) : b2n (decide (0 ≠ p)) + b2n (decide (1 ≠ p)) = 1 := by
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> rfl

theorem b2n_true2 : b2n true + b2n true = 2 := rfl

/-- FW has 4 configurations on each of the cells 3 and 4. -/
theorem fw_cell (Q r xx p k : Nat) (hr : r < 2) (hx : xx < 2) (hp : p < 2) (hk : k = 3 ∨ k = 4) :
    cnt (FWf Q r xx p k Q) (2 ^ 6) = 4 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  have e : ∀ x, FWf Q r xx p (j + 3) Q x =
      ((fun a => decide (a ≠ p)) (bit x j) && (fun a => decide (a = r)) (bit x (j + 1)) &&
        (fun a => decide (a ≠ p)) (bit x (j + 2)) && (fun a => decide (a = xx)) (bit x (j + 3))) := by
    intro x
    have : (decide (j + 3 = 3) || decide (j + 3 = 4)) = true := by
      rcases hk with h | h <;> simp [h]
    simp only [FWf, decide_true, Bool.true_and, this, show j + 3 - 3 = j by omega,
      show j + 3 - 2 = j + 1 by omega, show j + 3 - 1 = j + 2 by omega]
  refine (cnt_ext _ _ _ (fun x _ => e x)).trans ((cnt_prod4 (fun a => decide (a ≠ p))
    (fun a => decide (a = r)) (fun a => decide (a ≠ p)) (fun a => decide (a = xx)) 6 j
    (by omega)).trans ?_)
  rw [b2n_ne p hp, b2n_eqw r hr, b2n_eqw xx hx]

/-- D2: unvisited (the only possible visited member, `cfg (t-2)`, is removed). -/
theorem d2_unvis {M : Machine 6} {cfg : Nat → Config 6} {t : Nat} (hr : RunL M cfg t 6)
    (hR : (cfg t).head = 7) (s0 sm : Fin 6) (b4 b5 w w' : Fin 2)
    (hδ1 : M.δ s0 (.work b4) = some (sm, .work w, .R))
    (hδ2 : M.δ sm (.work b5) = some ((cfg t).state, .work w', .R)) (c : Config 6) (hcl : c.tape.length = 6)
    (hF : D2f s0.val b4.val b5.val (cfg (t - 2)).head (cfg (t - 2)).state.val (tapeNat (cfg (t - 2)).tape)
      c.head c.state.val (tapeNat c.tape) = true) : ¬ Vis cfg t c := by
  simp only [D2f, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hF
  obtain ⟨⟨⟨⟨h5, hs⟩, hb4⟩, hb5⟩, hne⟩ := hF
  intro hv
  obtain ⟨b, hb, hbv⟩ := get_of_bit c.tape 4 _ (by omega) hb4
  obtain ⟨b', hb', hbv'⟩ := get_of_bit c.tape 5 _ (by omega) hb5
  have e1 : b = b4 := Fin.ext hbv
  have e2 : b' = b5 := Fin.ext hbv'
  subst e1 e2
  have hst : c.state = s0 := Fin.ext hs
  rw [← hst] at hδ1
  have := unvis_d2R hr hR c hcl (by omega) (by omega) b (by rw [h5]; exact hb) sm w hδ1 b'
    (by rw [h5]; exact hb') w' hδ2 hv
  exact hne ⟨by rw [← this], by rw [← this], by rw [← this]⟩

/-- A state with `W = 0` has a fitting signature for every tape. -/
theorem w0_sig {n : Nat} (M : Machine n) (s : Nat) (h : (2 - pr (sigR M) s) * (2 - pr (sigL M) s) = 0)
    (c d : Nat) (hc : c < 2) (hd : d < 2) : (sigR M (2 * s + c) || sigL M (2 * s + d)) = true := by
  rcases Nat.mul_eq_zero.mp h with h1 | h1
  · have := pr_two (sigR M) s (by have := pr_le (sigR M) s; omega) c hc; simp [this]
  · have := pr_two (sigL M) s (by have := pr_le (sigL M) s; omega) d hd; simp [this]

/-- Count of D2 (inside `QbR`) when the core count is known. -/
theorem d2_gain (M : Machine 6) (X s0 b4 b5 h2 s2 x2 : Nat) (g : Nat → Bool) (hs0 : s0 < 6)
    (hg : ∀ x, g x = true → (decide (bit x 4 = b4) && decide (bit x 5 = b5) && QbR M 6 X 5 s0 x) = true) :
    cnt g (2 ^ 6) ≤ Gn6 M X (D2f s0 b4 b5 h2 s2 x2) + 1 := by
  have k1 : cnt (fun x => D2f s0 b4 b5 h2 s2 x2 5 s0 x && QbR M 6 X 5 s0 x) (2 ^ 6) ≤ Gn6 M X (D2f s0 b4 b5 h2 s2 x2) := by
    unfold Gn6
    have a := sumTo_term (fun s => cnt (fun x => D2f s0 b4 b5 h2 s2 x2 5 s x && QbR M 6 X 5 s x) (2 ^ 6)) s0 6 hs0
    have b := sumTo_term (fun hv => sumTo (fun s => cnt (fun x => D2f s0 b4 b5 h2 s2 x2 hv s x && QbR M 6 X hv s x) (2 ^ 6)) 6) 5 8 (by decide)
    omega
  have k2 := cnt_minus1 g x2 (2 ^ 6)
  have k3 : cnt (fun x => g x && !decide (x = x2)) (2 ^ 6) ≤
      cnt (fun x => D2f s0 b4 b5 h2 s2 x2 5 s0 x && QbR M 6 X 5 s0 x) (2 ^ 6) := by
    apply cnt_mono_pred; intro x hx
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hx
    have := hg x hx.1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    simp [D2f, this.1.1, this.1.2, this.2, hx.2]
  omega

end Stab

-- ===== (was N6Cls3.lean) =====
/-!
# n = 6 hand route, part 6c: class 3 (right-marker halts) closed: `t ≤ 2442`.

Case split of ../n6cls23/NOTES.md on P's two entries:
* B: one entry `b1` moves right into Q (signature `(Q,r,R)`), the other `b2` left into Q;
  B1 (X = Q), B2 (X = P, no Q-entry into P), B3 (X = P, a Q-entry into P);
* A: anything else.
Gains over T5 (2497): A ≥ 64, B1 ≥ 63, B2 ≥ 64, B3 ≥ 55.
-/
namespace Stab
open DLBAParity DP017

/-- The cls3 types: P = (1,0), Q = (1,2), all others pure. -/
structure Cls3 (M : Machine 6) (P Q : Fin 6) : Prop where
  hPQ : P ≠ Q
  aP : pr (sigR M) P.val = 1
  bP : pr (sigL M) P.val = 0
  aQ : pr (sigR M) Q.val = 1
  bQ : pr (sigL M) Q.val = 2
  hop : OthersPure (pr (sigR M)) (pr (sigL M)) 6 P.val Q.val

section
variable {M : Machine 6} {P Q : Fin 6}

theorem Cls3.ne (C : Cls3 M P Q) : P.val ≠ Q.val := fun e => C.hPQ (Fin.ext e)

theorem Cls3.rtarget (C : Cls3 M P Q) (s : Nat) (hs : s < 6) (h : 1 ≤ pr (sigR M) s) :
    s = Q.val ∨ pr (sigL M) s = 0 := by
  have := C.aP; have := C.bP
  by_cases e1 : s = P.val
  · subst e1; omega
  by_cases e2 : s = Q.val
  · exact Or.inl e2
  rcases C.hop s hs e1 e2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem Cls3.ltarget (C : Cls3 M P Q) (s : Nat) (hs : s < 6) (h : 1 ≤ pr (sigL M) s) :
    s = Q.val ∨ pr (sigR M) s = 0 := by
  have := C.aP; have := C.bP
  by_cases e1 : s = P.val
  · subst e1; omega
  by_cases e2 : s = Q.val
  · exact Or.inl e2
  rcases C.hop s hs e1 e2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem Cls3.a1 (C : Cls3 M P Q) (s : Nat) (hs : s < 6) (h : pr (sigR M) s = 1) : s = P.val ∨ s = Q.val := by
  by_cases e1 : s = P.val
  · exact Or.inl e1
  by_cases e2 : s = Q.val
  · exact Or.inr e2
  rcases C.hop s hs e1 e2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem Cls3.w0 (C : Cls3 M P Q) (s : Nat) (hs : s < 6) (h : s ≠ P.val) :
    (2 - pr (sigR M) s) * (2 - pr (sigL M) s) = 0 := by
  by_cases e2 : s = Q.val
  · subst e2; rw [C.bQ]; simp
  rcases C.hop s hs h e2 with ⟨e, _⟩ | ⟨_, e⟩
  · rw [e]; simp
  · rw [e]; simp

end

/-- The F2 family on cell 6. -/
noncomputable def G6f (M : Machine 6) (X : Nat) (hv s x : Nat) : Bool := decide (hv = 6) && F2R M X s x

theorem gn6_f2 (M : Machine 6) (X : Nat) :
    sumTo (fun s => cnt (fun x => F2R M X s x && !intoR M X (2 * s + bit x (6 - 1))) (2 ^ 6)) 6 ≤
      Gn6 M X (G6f M X) := by
  have k := sumTo_term (fun hv => sumTo (fun s => cnt (fun x => G6f M X hv s x && QbR M 6 X hv s x) (2 ^ 6)) 6) 6 8
    (by decide)
  have e : sumTo (fun s => cnt (fun x => G6f M X 6 s x && QbR M 6 X 6 s x) (2 ^ 6)) 6 =
      sumTo (fun s => cnt (fun x => F2R M X s x && !intoR M X (2 * s + bit x (6 - 1))) (2 ^ 6)) 6 := by
    apply sumTo_ext; intro s _; apply cnt_ext; intro x _
    rw [QbR_n M 6 X s x (by decide)]; simp [G6f]
  rw [e] at k
  exact k

theorem fentE_RQ_false (M : Machine 6) (P Q : Fin 6) (b : Fin 2) (w : Fin 2)
    (hδ : M.δ P (.work b) = some (Q, .work w, .R)) (hLQ : ∀ c, c < 2 → sigL M (2 * Q.val + c) = true)
    (hv s x : Nat) : FentE M P b hv s x = false := by
  rw [fentE_R M P b Q w hδ]
  simp [FentR, hLQ _ (bit_lt _ _)]

/-- Assembly of case B once the depth-2 family `F4` (on cell 5) is chosen. -/
theorem cls3_B_core {cfg : Nat → Config 6} {t : Nat} (hbal : Balanced M)
    (hr : RunL M cfg t 6) (h0 : (cfg 0).head = 1) (hR : (cfg t).head = 7)
    (C : Cls3 M P Q) (p r : Nat) (hp : p < 2) (hr2 : r < 2)
    (hRP : ∀ c, c < 2 → sigR M (2 * P.val + c) = decide (c = p))
    (hLP : ∀ c, c < 2 → sigL M (2 * P.val + c) = false)
    (hRQ : ∀ c, c < 2 → sigR M (2 * Q.val + c) = decide (c = r))
    (hLQ : ∀ c, c < 2 → sigL M (2 * Q.val + c) = true)
    (b1 b2 xx : Fin 2) (hb : b1 ≠ b2)
    (hδ1 : M.δ P (.work b1) = some (Q, .work ⟨r, hr2⟩, .R)) (hδ2 : M.δ P (.work b2) = some (Q, .work xx, .L))
    (F4 : Nat → Nat → Nat → Bool) (h4 : ∀ hv s x, F4 hv s x = true → hv = 5)
    (s4 : ∀ c, Vis cfg t c → F4 c.head c.state.val (tapeNat c.tape) = false)
    (hg : 23 ≤ Gn6 M (cfg t).state.val F4 + Gn6 M (cfg t).state.val (G6f M (cfg t).state.val)) :
    ∃ F1 F2 F3 F4 F5 : Nat → Nat → Nat → Bool,
      (∀ c, Vis cfg t c → (F1 c.head c.state.val (tapeNat c.tape) || F2 c.head c.state.val (tapeNat c.tape) ||
        F3 c.head c.state.val (tapeNat c.tape) || F4 c.head c.state.val (tapeNat c.tape) ||
        F5 c.head c.state.val (tapeNat c.tape)) = false) ∧
      (∀ hv s x, b2n (F1 hv s x) + b2n (F2 hv s x) + b2n (F3 hv s x) + b2n (F4 hv s x) + b2n (F5 hv s x) ≤ 1) ∧
      55 ≤ Gn6 M (cfg t).state.val F1 + Gn6 M (cfg t).state.val F2 + Gn6 M (cfg t).state.val F3 +
        Gn6 M (cfg t).state.val F4 + Gn6 M (cfg t).state.val F5 := by
  have h0' : (cfg 0).head ≤ 1 ∨ 6 ≤ (cfg 0).head := Or.inl (by omega)
  have hF1 := fentE_RQ_false M P Q b1 ⟨r, hr2⟩ hδ1 hLQ
  generalize hXg : (cfg t).state.val = X at hg ⊢
  refine ⟨FentE M P b1, FentE M P b2, FWf Q.val r xx.val p, F4, G6f M X, ?_, ?_, ?_⟩
  · intro c hv
    obtain ⟨hcl, _⟩ := vis_valid hr c hv
    simp only [Bool.or_eq_false_iff]
    refine ⟨⟨⟨⟨hF1 _ _ _, ?_⟩, ?_⟩, s4 c hv⟩, ?_⟩
    · cases h : FentE M P b2 c.head c.state.val (tapeNat c.tape)
      · rfl
      · exact absurd hv (fent_unvis hbal hr h0' P b2 c hcl h)
    · cases h : FWf Q.val r xx.val p c.head c.state.val (tapeNat c.tape)
      · rfl
      · exact absurd hv (fw_unvis hbal hr h0' P Q p r b1 b2 xx hr2 hRP hLP hδ1 hδ2 c hcl h)
    · cases h : G6f M X c.head c.state.val (tapeNat c.tape)
      · rfl
      · simp only [G6f, Bool.and_eq_true, decide_eq_true_eq] at h
        exact absurd hv (f2_unvis hr (by omega) (by decide) hR c h.1 (fun e => by rw [← e] at h0; omega)
          (by rw [hXg]; exact h.2))
  · intro hv s x
    apply b2n5_le1
    · rw [hF1]; simp
    · rw [hF1]; simp
    · rw [hF1]; simp
    · rw [hF1]; simp
    · rintro ⟨ha, hb'⟩
      rw [fentE_L M P b2 Q xx hδ2] at ha
      simp only [FentL, FWf, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ha hb'
      have hbit : bit x (hv - 2) = r := hb'.2.1.1.2
      have hsg : sigR M (2 * Q.val + bit x (hv - 2)) = false := ha.2.1.1.1
      rw [hbit, hRQ r hr2] at hsg; simp at hsg
    · rintro ⟨ha, hb'⟩
      have := h4 hv s x hb'
      rw [fentE_L M P b2 Q xx hδ2] at ha
      simp only [FentL, Bool.and_eq_true, decide_eq_true_eq] at ha; omega
    · rintro ⟨ha, hb'⟩
      have := (fent_Q M P b2 X hv s x ha).1
      simp only [G6f, Bool.and_eq_true, decide_eq_true_eq] at hb'; omega
    · rintro ⟨ha, hb'⟩
      have := h4 hv s x hb'
      simp only [FWf, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ha; omega
    · rintro ⟨ha, hb'⟩
      simp only [FWf, G6f, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ha hb'; omega
    · rintro ⟨ha, hb'⟩
      have := h4 hv s x ha
      simp only [G6f, Bool.and_eq_true, decide_eq_true_eq] at hb'; omega
  · -- F1(b2) ≥ 24, FW ≥ 8
    have t2 := fent_total6L M P b2 Q xx hδ2
    rw [C.aQ, C.aP, C.bP] at t2
    rw [← gn6_fent M X P b2] at t2
    have tw : 8 ≤ Gn6 M X (FWf Q.val r xx.val p) := by
      have e3 := fw_cell Q.val r xx.val p 3 hr2 xx.isLt hp (Or.inl rfl)
      have e4 := fw_cell Q.val r xx.val p 4 hr2 xx.isLt hp (Or.inr rfl)
      have q3 : cnt (FWf Q.val r xx.val p 3 Q.val) (2 ^ 6) ≤
          cnt (fun x => FWf Q.val r xx.val p 3 Q.val x && QbR M 6 X 3 Q.val x) (2 ^ 6) := by
        apply cnt_mono_pred; intro x hx
        rw [hx, QbR_mid M 6 X 3 Q.val x (by decide) (by decide), hLQ _ (bit_lt _ _)]; simp
      have q4 : cnt (FWf Q.val r xx.val p 4 Q.val) (2 ^ 6) ≤
          cnt (fun x => FWf Q.val r xx.val p 4 Q.val x && QbR M 6 X 4 Q.val x) (2 ^ 6) := by
        apply cnt_mono_pred; intro x hx
        rw [hx, QbR_mid M 6 X 4 Q.val x (by decide) (by decide), hLQ _ (bit_lt _ _)]; simp
      unfold Gn6
      rw [sumTo8]
      have a3 := sumTo_term (fun s => cnt (fun x => FWf Q.val r xx.val p 3 s x && QbR M 6 X 3 s x) (2 ^ 6)) Q.val 6 Q.isLt
      have a4 := sumTo_term (fun s => cnt (fun x => FWf Q.val r xx.val p 4 s x && QbR M 6 X 4 s x) (2 ^ 6)) Q.val 6 Q.isLt
      omega
    show 55 ≤ _ + _ + _ + Gn6 M X F4 + Gn6 M X (G6f M X)
    omega

theorem gn6_false (M : Machine 6) (X : Nat) : Gn6 M X (fun _ _ _ => false) = 0 := by
  unfold Gn6
  have : ∀ hv s, cnt (fun x => (fun _ _ _ => false) hv s x && QbR M 6 X hv s x) (2 ^ 6) = 0 := by
    intro hv s
    rw [cnt_ext _ (fun _ => false) _ (fun x _ => by simp), cnt_const]; rfl
  simp only [this, sumTo_zero_fn]

/-- The three sub-cases of B. -/
theorem cls3_B {cfg : Nat → Config 6} {t : Nat} (hbal : Balanced M)
    (hr : RunL M cfg t 6) (h0 : (cfg 0).head = 1) (hR : (cfg t).head = 7)
    (C : Cls3 M P Q) (hX : (cfg t).state = P ∨ (cfg t).state = Q) (haX : pr (sigR M) (cfg t).state.val = 1)
    (p r : Nat) (hp : p < 2) (hr2 : r < 2)
    (hRP : ∀ c, c < 2 → sigR M (2 * P.val + c) = decide (c = p))
    (hLP : ∀ c, c < 2 → sigL M (2 * P.val + c) = false)
    (hRQ : ∀ c, c < 2 → sigR M (2 * Q.val + c) = decide (c = r))
    (hLQ : ∀ c, c < 2 → sigL M (2 * Q.val + c) = true)
    (b1 b2 xx : Fin 2) (hb : b1 ≠ b2)
    (hδ1 : M.δ P (.work b1) = some (Q, .work ⟨r, hr2⟩, .R)) (hδ2 : M.δ P (.work b2) = some (Q, .work xx, .L)) :
    ∃ F1 F2 F3 F4 F5 : Nat → Nat → Nat → Bool,
      (∀ c, Vis cfg t c → (F1 c.head c.state.val (tapeNat c.tape) || F2 c.head c.state.val (tapeNat c.tape) ||
        F3 c.head c.state.val (tapeNat c.tape) || F4 c.head c.state.val (tapeNat c.tape) ||
        F5 c.head c.state.val (tapeNat c.tape)) = false) ∧
      (∀ hv s x, b2n (F1 hv s x) + b2n (F2 hv s x) + b2n (F3 hv s x) + b2n (F4 hv s x) + b2n (F5 hv s x) ≤ 1) ∧
      55 ≤ Gn6 M (cfg t).state.val F1 + Gn6 M (cfg t).state.val F2 + Gn6 M (cfg t).state.val F3 +
        Gn6 M (cfg t).state.val F4 + Gn6 M (cfg t).state.val F5 := by
  have hbb : ∀ b : Fin 2, b = b1 ∨ b = b2 := by
    intro b
    have := b.isLt; have := b1.isLt; have := b2.isLt
    have : b1.val ≠ b2.val := fun e => hb (Fin.ext e)
    rcases (by omega : b.val = b1.val ∨ b.val = b2.val) with e | e
    · exact Or.inl (Fin.ext e)
    · exact Or.inr (Fin.ext e)
  have f16 : 16 ≤ Gn6 M (cfg t).state.val (G6f M (cfg t).state.val) := by
    have := f2_gain M hbal (by decide) (cfg t).state.val (cfg t).state.isLt haX
    have := gn6_f2 M (cfg t).state.val
    simp only [show (2 : Nat) ^ (6 - 2) = 16 by rfl] at *
    omega
  rcases hX with hXP | hXQ
  · -- X = P
    by_cases hiQ : pr (intoR M P.val) Q.val = 0
    · -- B2
      refine cls3_B_core hbal hr h0 hR C p r hp hr2 hRP hLP hRQ hLQ b1 b2 xx hb hδ1 hδ2
        (fun _ _ _ => false) (fun _ _ _ h => by cases h) (fun _ _ => rfl) ?_
      rw [gn6_false]
      have hno : ∀ s, s < 6 → pr (sigR M) s = 1 → pr (intoR M (cfg t).state.val) s = 0 := by
        intro s hs ha
        rw [hXP]
        rcases C.a1 s hs ha with e | e
        · subst e
          have : ∀ b : Fin 2, intoR M P.val (2 * P.val + b.val) = false := by
            intro b
            cases h : intoR M P.val (2 * P.val + b.val)
            · rfl
            · obtain ⟨q', w', hδ', hq'⟩ := intoR_step M P b P.val h
              rcases hbb b with rfl | rfl
              · rw [hδ1] at hδ'; simp at hδ'; exact absurd (hδ'.1 ▸ hq') C.ne.symm
              · rw [hδ2] at hδ'; simp at hδ'
          have a0 := this 0; have a1 := this 1
          simp only [Fin.val_zero, Fin.val_one, Nat.add_zero] at a0 a1
          unfold pr; rw [a0, a1]; rfl
        · subst e; exact hiQ
      have := f2_gain2 M hbal (by decide) (cfg t).state.val (cfg t).state.isLt haX hno
      have := gn6_f2 M (cfg t).state.val
      simp only [show (2 : Nat) ^ (6 - 2) = 16 by rfl] at *
      omega
    · -- B3: a Q-entry moves right into P
      obtain ⟨ob, hob⟩ : ∃ ob : Fin 2, intoR M P.val (2 * Q.val + ob.val) = true := by
        unfold pr at hiQ
        cases h0' : intoR M P.val (2 * Q.val) <;> cases h1' : intoR M P.val (2 * Q.val + 1) <;>
          simp [h0', h1', b2n] at hiQ
        · exact ⟨1, h1'⟩
        · exact ⟨0, by simpa using h0'⟩
        · exact ⟨0, by simpa using h0'⟩
      obtain ⟨q', w', hδQ, hq'⟩ := intoR_step M Q ob P.val hob
      have hq : q' = (cfg t).state := by rw [hXP]; exact Fin.ext hq'
      rw [hq] at hδQ
      let F4 := D2f P.val b1.val ob.val (cfg (t - 2)).head (cfg (t - 2)).state.val (tapeNat (cfg (t - 2)).tape)
      refine cls3_B_core hbal hr h0 hR C p r hp hr2 hRP hLP hRQ hLQ b1 b2 xx hb hδ1 hδ2 F4
        (fun hv s x h => by simp only [F4, D2f, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1) ?_ ?_
      · intro c hv
        obtain ⟨hcl, _⟩ := vis_valid hr c hv
        cases h : F4 c.head c.state.val (tapeNat c.tape)
        · rfl
        · exact absurd hv (d2_unvis hr hR P Q b1 ob ⟨r, hr2⟩ w' hδ1 hδQ c hcl h)
      · have k := d2_gain M (cfg t).state.val P.val b1.val ob.val (cfg (t - 2)).head (cfg (t - 2)).state.val
          (tapeNat (cfg (t - 2)).tape)
          (fun x => (fun _ => true) (bit x 2) && (fun a => decide (a = p)) (bit x (2 + 1)) &&
            (fun a => decide (a = b1.val)) (bit x (2 + 2)) && (fun a => decide (a = ob.val)) (bit x (2 + 3)))
          P.isLt (by
            intro x hx
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.true_and] at hx
            rw [QbR_mid M 6 _ 5 P.val x (by decide) (by decide), hRP _ (bit_lt _ _)]
            simp [hx])
        have c8 : cnt (fun x => (fun _ => true) (bit x 2) && (fun a => decide (a = p)) (bit x (2 + 1)) &&
            (fun a => decide (a = b1.val)) (bit x (2 + 2)) && (fun a => decide (a = ob.val)) (bit x (2 + 3)))
            (2 ^ 6) = 8 := by
          refine (cnt_prod4 (fun _ => true) (fun a => decide (a = p)) (fun a => decide (a = b1.val))
            (fun a => decide (a = ob.val)) 6 2 (by decide)).trans ?_
          show (b2n true + b2n true) * (b2n (decide (0 = p)) + b2n (decide (1 = p))) *
            (b2n (decide (0 = b1.val)) + b2n (decide (1 = b1.val))) *
            (b2n (decide (0 = ob.val)) + b2n (decide (1 = ob.val))) * 2 ^ (6 - 4) = 8
          rw [b2n_eqw p hp, b2n_eqw b1.val b1.isLt, b2n_eqw ob.val ob.isLt]; rfl
        show 23 ≤ Gn6 M (cfg t).state.val (D2f P.val b1.val ob.val (cfg (t - 2)).head (cfg (t - 2)).state.val
          (tapeNat (cfg (t - 2)).tape)) + _
        omega
  · -- B1: X = Q; the owner of (P, p, R) is not P
    obtain ⟨o, bo, q'', w'', hδo, hk⟩ := sig_entry_R M (2 * P.val + p) (by rw [hRP p hp]; simp)
    have hq'' : q'' = P ∧ w''.val = p := by
      have := w''.isLt; exact ⟨Fin.ext (by omega), by omega⟩
    obtain ⟨rfl, -⟩ := hq''
    have hoP : o ≠ q'' := by
      intro e; subst e
      rcases hbb bo with rfl | rfl
      · rw [hδ1] at hδo; simp at hδo; exact C.hPQ hδo.1.symm
      · rw [hδ2] at hδo; simp at hδo
    rw [← hXQ] at hδ1
    let F4 := D2f o.val bo.val b1.val (cfg (t - 2)).head (cfg (t - 2)).state.val (tapeNat (cfg (t - 2)).tape)
    rw [hXQ] at hδ1
    refine cls3_B_core hbal hr h0 hR C p r hp hr2 hRP hLP hRQ hLQ b1 b2 xx hb hδ1 hδ2 F4
      (fun hv s x h => by simp only [F4, D2f, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1) ?_ ?_
    · intro c hv
      obtain ⟨hcl, _⟩ := vis_valid hr c hv
      cases h : F4 c.head c.state.val (tapeNat c.tape)
      · rfl
      · rw [← hXQ] at hδ1
        exact absurd hv (d2_unvis hr hR o q'' bo b1 w'' ⟨r, hr2⟩ hδo hδ1 c hcl h)
    · have hW0 := C.w0 o.val o.isLt (fun e => hoP (Fin.ext e))
      have k := d2_gain M (cfg t).state.val o.val bo.val b1.val (cfg (t - 2)).head (cfg (t - 2)).state.val
        (tapeNat (cfg (t - 2)).tape)
        (fun x => (fun _ => true) (bit x 2) && (fun _ => true) (bit x (2 + 1)) &&
          (fun a => decide (a = bo.val)) (bit x (2 + 2)) && (fun a => decide (a = b1.val)) (bit x (2 + 3)))
        o.isLt (by
          intro x hx
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.true_and] at hx
          rw [QbR_mid M 6 _ 5 o.val x (by decide) (by decide), w0_sig M o.val hW0 _ _ (bit_lt _ _) (bit_lt _ _)]
          simp [hx])
      have c16 : cnt (fun x => (fun _ => true) (bit x 2) && (fun _ => true) (bit x (2 + 1)) &&
          (fun a => decide (a = bo.val)) (bit x (2 + 2)) && (fun a => decide (a = b1.val)) (bit x (2 + 3)))
          (2 ^ 6) = 16 := by
        refine (cnt_prod4 (fun _ => true) (fun _ => true) (fun a => decide (a = bo.val))
          (fun a => decide (a = b1.val)) 6 2 (by decide)).trans ?_
        show (b2n true + b2n true) * (b2n true + b2n true) *
          (b2n (decide (0 = bo.val)) + b2n (decide (1 = bo.val))) *
          (b2n (decide (0 = b1.val)) + b2n (decide (1 = b1.val))) * 2 ^ (6 - 4) = 16
        rw [b2n_eqw bo.val bo.isLt, b2n_eqw b1.val b1.isLt]; rfl
      show 23 ≤ Gn6 M (cfg t).state.val (D2f o.val bo.val b1.val (cfg (t - 2)).head (cfg (t - 2)).state.val
        (tapeNat (cfg (t - 2)).tape)) + _
      omega

/-- Gain of one entry of P (F1): 0 if it moves right into Q, 24 if left into Q, else 48. -/
theorem entry_gain (hbal : Balanced M) (C : Cls3 M P Q) (X : Nat) (b : Fin 2) :
    (∃ w, M.δ P (.work b) = some (Q, .work w, .R)) ∨
    (∃ xx, M.δ P (.work b) = some (Q, .work xx, .L) ∧ 24 ≤ Gn6 M X (FentE M P b)) ∨
    48 ≤ Gn6 M X (FentE M P b) := by
  obtain ⟨q', w, d, hδ⟩ := entry_def M hbal P b
  rw [gn6_fent]
  cases d with
  | R =>
    have t := fent_total6R M P b q' w hδ
    rw [C.aP, C.bP] at t
    have ha := pr_pos (sigR M) q'.val w.val w.isLt (sigR_of M P b q' w hδ)
    rcases C.rtarget q'.val q'.isLt ha with e | e
    · exact Or.inl ⟨w, by rw [hδ, show q' = Q from Fin.ext e]⟩
    · rw [e] at t; exact Or.inr (Or.inr (by omega))
  | L =>
    have t := fent_total6L M P b q' w hδ
    rw [C.aP, C.bP] at t
    have ha := pr_pos (sigL M) q'.val w.val w.isLt (sigL_of M P b q' w hδ)
    rcases C.ltarget q'.val q'.isLt ha with e | e
    · have e' : q' = Q := Fin.ext e
      subst e'
      rw [C.aQ] at t
      exact Or.inr (Or.inl ⟨w, hδ, by omega⟩)
    · rw [e] at t; exact Or.inr (Or.inr (by omega))

/-- The case-B pattern of P's entries. -/
def CaseB (M : Machine 6) (P Q : Fin 6) : Prop :=
  ∃ b1 b2 w1 xx : Fin 2, b1 ≠ b2 ∧ M.δ P (.work b1) = some (Q, .work w1, .R) ∧
    M.δ P (.work b2) = some (Q, .work xx, .L)

/-- Case A: F1 over both P entries ≥ 48, F2 ≥ 16. -/
theorem cls3_A {cfg : Nat → Config 6} {t : Nat} (hbal : Balanced M)
    (hr : RunL M cfg t 6) (h0 : (cfg 0).head = 1) (hR : (cfg t).head = 7)
    (C : Cls3 M P Q) (haX : pr (sigR M) (cfg t).state.val = 1) (hB : ¬ CaseB M P Q) :
    ∃ F1 F2 F3 F4 F5 : Nat → Nat → Nat → Bool,
      (∀ c, Vis cfg t c → (F1 c.head c.state.val (tapeNat c.tape) || F2 c.head c.state.val (tapeNat c.tape) ||
        F3 c.head c.state.val (tapeNat c.tape) || F4 c.head c.state.val (tapeNat c.tape) ||
        F5 c.head c.state.val (tapeNat c.tape)) = false) ∧
      (∀ hv s x, b2n (F1 hv s x) + b2n (F2 hv s x) + b2n (F3 hv s x) + b2n (F4 hv s x) + b2n (F5 hv s x) ≤ 1) ∧
      55 ≤ Gn6 M (cfg t).state.val F1 + Gn6 M (cfg t).state.val F2 + Gn6 M (cfg t).state.val F3 +
        Gn6 M (cfg t).state.val F4 + Gn6 M (cfg t).state.val F5 := by
  have h0' : (cfg 0).head ≤ 1 ∨ 6 ≤ (cfg 0).head := Or.inl (by omega)
  have f16 : 16 ≤ Gn6 M (cfg t).state.val (G6f M (cfg t).state.val) := by
    have := f2_gain M hbal (by decide) (cfg t).state.val (cfg t).state.isLt haX
    have := gn6_f2 M (cfg t).state.val
    simp only [show (2 : Nat) ^ (6 - 2) = 16 by rfl] at *
    omega
  have g48 : 48 ≤ Gn6 M (cfg t).state.val (FentE M P 0) + Gn6 M (cfg t).state.val (FentE M P 1) := by
    have hne : (0 : Fin 2) ≠ 1 := by decide
    rcases entry_gain hbal C (cfg t).state.val 0 with ⟨w0, h0R⟩ | ⟨x0, h0L, g0⟩ | g0 <;>
    rcases entry_gain hbal C (cfg t).state.val 1 with ⟨w1, h1R⟩ | ⟨x1, h1L, g1⟩ | g1
    · exfalso
      obtain ⟨c, hc, hRQ⟩ := pr1_char (sigR M) Q.val C.aQ
      have s0 := sigR_of M P 0 Q w0 h0R; have s1 := sigR_of M P 1 Q w1 h1R
      rw [hRQ _ w0.isLt] at s0; rw [hRQ _ w1.isLt] at s1
      simp only [decide_eq_true_eq] at s0 s1
      have e : w0 = w1 := Fin.ext (by omega)
      subst e
      have := resR_inj M hbal _ _ _ (by have := P.isLt; simp; omega) (by have := P.isLt; simp; omega)
        (resR_of M P 0 Q w0 h0R) (resR_of M P 1 Q w0 h1R)
      simp at this
    · exact absurd ⟨0, 1, w0, x1, hne, h0R, h1L⟩ hB
    · omega
    · exact absurd ⟨1, 0, w1, x0, hne.symm, h1R, h0L⟩ hB
    · omega
    · omega
    · omega
    · omega
    · omega
  refine ⟨FentE M P 0, FentE M P 1, G6f M (cfg t).state.val, fun _ _ _ => false, fun _ _ _ => false, ?_, ?_, ?_⟩
  · intro c hv
    obtain ⟨hcl, _⟩ := vis_valid hr c hv
    simp only [Bool.or_false, Bool.or_eq_false_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases h : FentE M P 0 c.head c.state.val (tapeNat c.tape)
      · rfl
      · exact absurd hv (fent_unvis hbal hr h0' P 0 c hcl h)
    · cases h : FentE M P 1 c.head c.state.val (tapeNat c.tape)
      · rfl
      · exact absurd hv (fent_unvis hbal hr h0' P 1 c hcl h)
    · cases h : G6f M (cfg t).state.val c.head c.state.val (tapeNat c.tape)
      · rfl
      · simp only [G6f, Bool.and_eq_true, decide_eq_true_eq] at h
        exact absurd hv (f2_unvis hr (by omega) (by decide) hR c h.1 (fun e => by rw [← e] at h0; omega) h.2)
  · intro hv s x
    apply b2n5_le1
    · exact fent_disj M hbal P P 0 1 (by simp) hv s x
    · rintro ⟨ha, hb'⟩
      have := (fent_Q M P 0 (cfg t).state.val hv s x ha).1
      simp only [G6f, Bool.and_eq_true, decide_eq_true_eq] at hb'; omega
    · rintro ⟨_, h⟩; cases h
    · rintro ⟨_, h⟩; cases h
    · rintro ⟨ha, hb'⟩
      have := (fent_Q M P 1 (cfg t).state.val hv s x ha).1
      simp only [G6f, Bool.and_eq_true, decide_eq_true_eq] at hb'; omega
    · rintro ⟨_, h⟩; cases h
    · rintro ⟨_, h⟩; cases h
    · rintro ⟨_, h⟩; cases h
    · rintro ⟨_, h⟩; cases h
    · rintro ⟨_, h⟩; cases h
  · rw [gn6_false]; omega

/-- **Class 3 closed** (right-marker halts): `t ≤ 2442`. -/
theorem n6_cls3 (M : Machine 6) (t : Nat) (hbal : Balanced M) (hh : HaltsAt M (bbStart 6 (by decide)) t)
    (hR : (cfgOf M (bbStart 6 (by decide)) t).head = 7) (hW : sumTo (Wq M) 6 = 2)
    (haX : pr (sigR M) (cfgOf M (bbStart 6 (by decide)) t).state.val = 1)
    (P Q : Nat) (hP : P < 6) (hQ : Q < 6) (hPQ : P ≠ Q) (aP : pr (sigR M) P = 1) (bP : pr (sigL M) P = 0)
    (aQ : pr (sigR M) Q = 1) (bQ : pr (sigL M) Q = 2) (hop : OthersPure (pr (sigR M)) (pr (sigL M)) 6 P Q)
    (hX : (cfgOf M (bbStart 6 (by decide)) t).state.val = P ∨ (cfgOf M (bbStart 6 (by decide)) t).state.val = Q) :
    t ≤ 2442 := by
  obtain ⟨hr, h0⟩ := runL_bb 6 (by decide) M t hh
  have h0' : (cfgOf M (bbStart 6 (by decide)) 0).head = 1 := by rw [h0]; rfl
  let pP : Fin 6 := ⟨P, hP⟩
  let pQ : Fin 6 := ⟨Q, hQ⟩
  have C : Cls3 M pP pQ := ⟨fun e => hPQ (congrArg Fin.val e), aP, bP, aQ, bQ, hop⟩
  have hfam : ∃ F1 F2 F3 F4 F5 : Nat → Nat → Nat → Bool,
      (∀ c, Vis (cfgOf M (bbStart 6 (by decide))) t c → (F1 c.head c.state.val (tapeNat c.tape) ||
        F2 c.head c.state.val (tapeNat c.tape) ||
        F3 c.head c.state.val (tapeNat c.tape) || F4 c.head c.state.val (tapeNat c.tape) ||
        F5 c.head c.state.val (tapeNat c.tape)) = false) ∧
      (∀ hv s x, b2n (F1 hv s x) + b2n (F2 hv s x) + b2n (F3 hv s x) + b2n (F4 hv s x) + b2n (F5 hv s x) ≤ 1) ∧
      55 ≤ Gn6 M (cfgOf M (bbStart 6 (by decide)) t).state.val F1 +
        Gn6 M (cfgOf M (bbStart 6 (by decide)) t).state.val F2 +
        Gn6 M (cfgOf M (bbStart 6 (by decide)) t).state.val F3 +
        Gn6 M (cfgOf M (bbStart 6 (by decide)) t).state.val F4 +
        Gn6 M (cfgOf M (bbStart 6 (by decide)) t).state.val F5 := by
    by_cases hB : CaseB M pP pQ
    · obtain ⟨b1, b2, w1, xx, hb, hδ1, hδ2⟩ := hB
      obtain ⟨p, hp, hRP⟩ := pr1_char (sigR M) P aP
      obtain ⟨r, hr2, hRQ⟩ := pr1_char (sigR M) Q aQ
      have hLP : ∀ c, c < 2 → sigL M (2 * P + c) = false := fun c hc => pr_zero _ _ bP c hc
      have hLQ : ∀ c, c < 2 → sigL M (2 * Q + c) = true := fun c hc => pr_two _ _ bQ c hc
      have hw1 : w1 = ⟨r, hr2⟩ := by
        have := sigR_of M pP b1 pQ w1 hδ1
        rw [show pQ.val = Q from rfl, hRQ _ w1.isLt] at this
        simp only [decide_eq_true_eq] at this
        exact Fin.ext this
      subst hw1
      have hX' : (cfgOf M (bbStart 6 (by decide)) t).state = pP ∨ (cfgOf M (bbStart 6 (by decide)) t).state = pQ := by
        rcases hX with e | e
        · exact Or.inl (Fin.ext e)
        · exact Or.inr (Fin.ext e)
      exact cls3_B hbal hr h0' hR C hX' haX p r hp hr2 hRP hLP hRQ hLQ b1 b2 xx hb hδ1 hδ2
    · exact cls3_A hbal hr h0' hR C haX hB
  obtain ⟨F1, F2, F3, F4, F5, hu, hd, hg⟩ := hfam
  have hT := t5_ext5 M t hbal hh hR F1 F2 F3 F4 F5 hu hd
  rw [haX, hW] at hT
  omega

end Stab

-- ===== (was RightEndN6.lean) =====
/-!
# n = 6 hand route, part 7: every right-marker halt at n = 6 has `t ≤ 2446`, and the n = 6 half
of DP-018 (`evenFam 1` halts at 2447 from the blank 6-cell start).

Also: DP-018 (`RightEndEvenShorter`) for every even `n` except `n = 4`, and the reduction
`rightEnd_of_4'`: the n = 4 case alone (plus `IsBB 2 19`) gives the full target.
Even `n ≥ 8`: `T6.t6` gives `IsBB n v` with `v = (n²+n-4)2ⁿ+2n+3` odd, and a right-marker halt has
even `t` (head parity), so `t < v`.
-/
namespace N6Right
open DLBAParity DP017 Stab

theorem step_head {q : Nat} (M : Machine q) (c d : Config q) (h : step M c = some d) :
    d.head = c.head + 1 ∨ d.head + 1 = c.head := by
  unfold step at h
  rcases hδ : M.δ c.state (read c) with _ | ⟨q', s, dir⟩
  · simp [hδ] at h
  · simp only [hδ] at h
    split at h
    all_goals (try (simp at h; done))
    all_goals
      split at h <;> simp at h <;> subst h <;> simp <;> omega

theorem run_head {q : Nat} (M : Machine q) :
    ∀ (t : Nat) (c d : Config q), run M t c = some d → d.head % 2 = (c.head + t) % 2 := by
  intro t
  induction t with
  | zero =>
    intro c d h
    simp only [run, Option.some.injEq] at h
    subst h
    simp
  | succ t ih =>
    intro c d h
    change (step M c).bind (run M t) = some d at h
    cases hs : step M c with
    | none => simp [hs] at h
    | some e =>
      simp only [hs, Option.bind_some] at h
      have h1 := ih e d h
      have h2 := step_head M c e hs
      omega

/-- **n = 6, right marker**: every 6-state machine halting on the right marker (cell 7) from the
blank start has `t ≤ 2446`. -/
theorem right6 (h : 0 < 6) (M : Machine 6) (t : Nat) (hh : HaltsAtCell M (bbStart 6 h) t 7) :
    t ≤ 2446 := by
  obtain ⟨c, hr, hs, hp⟩ := hh
  have hha : HaltsAt M (bbStart 6 h) t := ⟨c, hr, hs⟩
  have hev : t % 2 = 0 := by
    have := run_head M t _ c hr
    rw [hp, show (bbStart 6 h).head = 1 from rfl] at this
    omega
  by_cases hbal : Balanced M
  · by_cases hpure : ∀ s, s < 6 → Pure M s
    · have := t4_bb 6 h (by decide) M hbal hpure t hha
      simp only [show (6 * 6 + 6 - 4) * 2 ^ 6 + 2 * 6 + 3 = 2447 by rfl] at this
      omega
    · have himp : ∃ s, s < 6 ∧ ¬ Pure M s := by
        apply Classical.byContradiction; intro hn
        exact hpure (fun s hs => Classical.byContradiction (fun hp' => hn ⟨s, hs, hp'⟩))
      have hR : (cfgOf M (bbStart 6 (by decide)) t).head = 7 := by
        simp only [cfgOf, hr, Option.getD_some]; exact hp
      rcases n6_right M t hbal himp hha hR with h1 | ⟨hW, haX, P, Q, hP, hQ, hPQ, aP, bP, aQ, bQ, hop, hX⟩
      · omega
      · have := n6_cls3 M t hbal hha hR hW haX P Q hP hQ hPQ aP bP aQ bQ hop hX
        omega
  · have := t2 6 h M t hbal hha
    simp only [show (6 * 6 + 1) * 2 ^ 6 + 6 - 1 = 2373 by rfl] at this
    omega

/-- `evenFam 1` (6 states) halts at 2447 from the blank 6-cell start. -/
theorem evenFam1_halts (h : 0 < 6) : HaltsAt (EvenFam.evenFam 1) (bbStart 6 h) 2447 :=
  EvenFam.evenFam_halts 1 6 (by decide)

/-- **DP-018, n = 6 half**: every right-marker halt at n = 6 is beaten by some 6-state machine. -/
theorem rightEnd_6 (h : 0 < 6) (M : Machine 6) (t : Nat) (hh : HaltsAtCell M (bbStart 6 h) t (6 + 1)) :
    ∃ (M' : Machine 6) (t' : Nat), HaltsAt M' (bbStart 6 h) t' ∧ t < t' :=
  ⟨EvenFam.evenFam 1, 2447, evenFam1_halts h, by have := right6 h M t hh; omega⟩

/-- A right-marker halt from `bbStart` with `n` even happens at an even time. -/
theorem right_even (n : Nat) (h : 0 < n) (M : Machine n) (t : Nat) (hev : n % 2 = 0)
    (hh : HaltsAtCell M (bbStart n h) t (n + 1)) : HaltsAt M (bbStart n h) t ∧ t % 2 = 0 := by
  obtain ⟨c, hr, hs, hp⟩ := hh
  have h1 := run_head M t _ c hr
  have h2 : (bbStart n h).head = 1 := rfl
  rw [h2, hp] at h1
  exact ⟨⟨c, hr, hs⟩, by omega⟩

/-- If `IsBB n v` with `v` odd and `n` even, right-marker halts are beaten. -/
theorem of_isBB (n v : Nat) (hbb : IsBB n v) (hv : v % 2 = 1) (h : 0 < n) (M : Machine n)
    (t : Nat) (hev : n % 2 = 0) (hh : HaltsAtCell M (bbStart n h) t (n + 1)) :
    ∃ (M' : Machine n) (t' : Nat), HaltsAt M' (bbStart n h) t' ∧ t < t' := by
  obtain ⟨hh', ht⟩ := right_even n h M t hev hh
  obtain ⟨_, ⟨M', hM'⟩, hub⟩ := hbb
  have hle := hub M t hh'
  refine ⟨M', v, hM', ?_⟩
  have : t ≠ v := by intro e; subst e; omega
  omega

theorem val_odd (n : Nat) (hn : 8 ≤ n) : ((n * n + n - 4) * 2 ^ n + 2 * n + 3) % 2 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.pow_succ]
  have : ((m + 1) * (m + 1) + (m + 1) - 4) * (2 ^ m * 2) = (((m + 1) * (m + 1) + (m + 1) - 4) * 2 ^ m) * 2 := by
    rw [Nat.mul_assoc]
  omega

/-- DP-018 for even `n ≥ 8`. -/
theorem rightEnd_ge8 (n : Nat) (h : 0 < n) (M : Machine n) (t : Nat) (hn : 8 ≤ n)
    (hev : n % 2 = 0) (hh : HaltsAtCell M (bbStart n h) t (n + 1)) :
    ∃ (M' : Machine n) (t' : Nat), HaltsAt M' (bbStart n h) t' ∧ t < t' :=
  of_isBB n _ (T6.t6 T6.t4_holds n hn hev) (val_odd n hn) h M t hev hh

/-- DP-018 for `n = 2`, given `IsBB 2 19`. -/
theorem rightEnd_2 (hBB2 : IsBB 2 19) (h : 0 < 2) (M : Machine 2) (t : Nat)
    (hh : HaltsAtCell M (bbStart 2 h) t (2 + 1)) :
    ∃ (M' : Machine 2) (t' : Nat), HaltsAt M' (bbStart 2 h) t' ∧ t < t' :=
  of_isBB 2 19 hBB2 (by decide) h M t (by decide) hh

/-- **Reduction of DP-018 to its n = 4 case** (n = 2 from `IsBB 2 19`, n = 6 from `rightEnd_6`,
even n ≥ 8 from `rightEnd_ge8`). -/
theorem rightEnd_of_4' (hBB2 : IsBB 2 19)
    (h4 : ∀ (h : 0 < 4) (M : Machine 4) (t : Nat), HaltsAtCell M (bbStart 4 h) t (4 + 1) →
      ∃ (M' : Machine 4) (t' : Nat), HaltsAt M' (bbStart 4 h) t' ∧ t < t') :
    Targets.RightEndEvenShorter := by
  intro n h M t hev hh
  by_cases e4 : n = 4
  · subst e4; exact h4 h M t hh
  by_cases e6 : n = 6
  · subst e6; exact rightEnd_6 h M t hh
  by_cases e2 : n = 2
  · subst e2; exact rightEnd_2 hBB2 h M t hh
  exact rightEnd_ge8 n h M t (by omega) hev hh

end N6Right

-- ===== (was RightEndOf4.lean) =====
/-!
# DP-018 `RightEndEvenShorter` from its n = 4 case

`N6Right.rightEnd_of_4'` with `IsBB 2 19` discharged by `DLBAParity.Solved.BB2`. Only the n = 4
case (every 4-state machine halting on the right marker, cell 5, is beaten by a longer halt) is
left as a hypothesis; it is NOT proved here.
-/
namespace N6Right
open DLBAParity

theorem rightEnd_of_4
    (h4 : ∀ (h : 0 < 4) (M : Machine 4) (t : Nat), HaltsAtCell M (bbStart 4 h) t (4 + 1) →
      ∃ (M' : Machine 4) (t' : Nat), HaltsAt M' (bbStart 4 h) t' ∧ t < t') :
    Targets.RightEndEvenShorter :=
  rightEnd_of_4' Solved.BB2 h4

end N6Right
