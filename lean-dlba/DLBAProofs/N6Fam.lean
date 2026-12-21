import DLBAProofs.N6Core

-- ===== (was N6F1.lean) =====
/-!
# n = 6 hand route, part 4c: family F1 (level 2 of Lemma U), per entry, and its soundness.

For a work entry `(p, b)` with `δ p b = (q', w, d)`, `FentE M p b hv s x` marks the
configurations `z = (q', hv, x)` whose ONLY predecessor is the interior source
`y = (p, hv ∓ 1, x[·:=b])` (the successor of `y`):
* `d = R` (`FentR`): `3 ≤ hv ≤ n-1`, `x_{hv-2} = w`, `z` has no left signature
  (`¬ sigL(q', x_hv)`), `y` is a source (`¬ sigR(p, x_{hv-3})`, `¬ sigL(p, x_{hv-1})`);
* `d = L` (`FentL`): `2 ≤ hv ≤ n-2`, `x_hv = w`, `¬ sigR(q', x_{hv-2})`,
  `¬ sigR(p, x_{hv-1})`, `¬ sigL(p, x_{hv+1})`.
`source_unvis`: interior sources are unvisited; `fent_unvis`: so are these `z`.
Start: any `cfg 0` not on cells `2 … n-1` (`h0`), so bbStart and the mirrored start (cell n) both fit.
-/
namespace Stab
open DLBAParity DP017

def FentR {q : Nat} (M : Machine q) (n p q' w hv s x : Nat) : Bool :=
  decide (s = q') && decide (3 ≤ hv) && decide (hv + 1 ≤ n) &&
  (!sigR M (2 * p + bit x (hv - 3)) && decide (bit x (hv - 2) = w) && !sigL M (2 * p + bit x (hv - 1)) &&
    !sigL M (2 * q' + bit x hv))

def FentL {q : Nat} (M : Machine q) (n p q' w hv s x : Nat) : Bool :=
  decide (s = q') && decide (2 ≤ hv) && decide (hv + 2 ≤ n) &&
  (!sigR M (2 * q' + bit x (hv - 2)) && !sigR M (2 * p + bit x (hv - 1)) && decide (bit x hv = w) &&
    !sigL M (2 * p + bit x (hv + 1)))

/-- The family of entry `(p, b)`. -/
def FentE {n : Nat} (M : Machine n) (p : Fin n) (b : Fin 2) (hv s x : Nat) : Bool :=
  match M.δ p (.work b) with
  | some (q', .work w, .R) => FentR M n p.val q'.val w.val hv s x
  | some (q', .work w, .L) => FentL M n p.val q'.val w.val hv s x
  | _ => false

theorem bit_set_ne (l : List (Fin 2)) (i j : Nat) (w : Fin 2) (hj : j < l.length) (hij : i ≠ j) :
    bit (tapeNat (l.set i w)) j = bit (tapeNat l) j := by
  obtain ⟨b, hb⟩ := exists_get l j hj
  rw [tapeNat_bit l j b hb, tapeNat_bit _ j b (by rw [List.getElem?_set_ne hij]; exact hb)]

theorem bit_set_eq (l : List (Fin 2)) (i : Nat) (w : Fin 2) (hi : i < l.length) :
    bit (tapeNat (l.set i w)) i = w.val :=
  tapeNat_bit _ i w (get_set_self l i w hi)

theorem vis_valid {q : Nat} {M : Machine q} {cfg : Nat → Config q} {t L : Nat} (hr : RunL M cfg t L)
    (c : Config q) (hv : Vis cfg t c) : c.tape.length = L ∧ c.head ≤ L + 1 := by
  obtain ⟨i, hi, rfl⟩ := hv
  exact ⟨hr.len i (by omega), hr.hd i (by omega)⟩

/-- Interior sources (cells `2 … n-1`, no fitting signature) are unvisited. -/
theorem source_unvis {n : Nat} {M : Machine n} {cfg : Nat → Config n} {t : Nat} (hr : RunL M cfg t n)
    (h0 : (cfg 0).head ≤ 1 ∨ n ≤ (cfg 0).head) (y : Config n) (h2 : 2 ≤ y.head) (hn : y.head + 1 ≤ n)
    (hR : sigR M (2 * y.state.val + bit (tapeNat y.tape) (y.head - 2)) = false)
    (hL : sigL M (2 * y.state.val + bit (tapeNat y.tape) y.head) = false) : ¬ Vis cfg t y := by
  apply unvis_allpred hr y (fun e => by rw [← e] at h0; omega)
  intro z hz hvz
  obtain ⟨hzl, hzh⟩ := vis_valid hr z hvz
  rcases step_moves M z y hz with e | e
  · have := arrive_R M z y n z.head hzl hz rfl (by omega) (by omega) e
    rw [show z.head - 1 = y.head - 2 by omega] at this
    rw [this] at hR; cases hR
  · have := arrive_L M z y n y.head hzl hz e (by omega) rfl
    rw [this] at hL; cases hL

theorem fentR_unvis {n : Nat} {M : Machine n} {cfg : Nat → Config n} {t : Nat} (hbal : Balanced M)
    (hr : RunL M cfg t n) (h0 : (cfg 0).head ≤ 1 ∨ n ≤ (cfg 0).head) (p : Fin n) (b : Fin 2) (q' : Fin n) (w : Fin 2)
    (hδ : M.δ p (.work b) = some (q', .work w, .R)) (c : Config n) (hcl : c.tape.length = n)
    (hF : FentR M n p.val q'.val w.val c.head c.state.val (tapeNat c.tape) = true) : ¬ Vis cfg t c := by
  simp only [FentR, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hF
  obtain ⟨⟨⟨hs, h3⟩, hn⟩, ⟨⟨⟨hy1, hw⟩, hy2⟩, hzL⟩⟩ := hF
  apply unvis_allpred hr c (fun e => by rw [← e] at h0; omega)
  intro y hy hvy
  obtain ⟨hyl, hyh⟩ := vis_valid hr y hvy
  rcases step_moves M y c hy with e | e
  · -- the right-moving predecessor is the source `(p, hv-1)`
    obtain ⟨b', w', hb', hδ', ht⟩ := stepR_shape M y c (by omega) (by omega) hy e
    have hw' : w'.val = w.val := by
      have := bit_set_eq y.tape (y.head - 1) w' (by omega)
      rw [← ht, show y.head - 1 = c.head - 2 by omega, hw] at this; exact this.symm
    have hww : w' = w := Fin.ext hw'
    subst hww
    have r1 := resR_of M y.state b' c.state w' hδ'
    have r2 := resR_of M p b q' w' hδ
    have hcq : c.state = q' := Fin.ext hs
    rw [hcq] at r1
    have he := resR_inj M hbal _ _ _ (by have := y.state.isLt; have := b'.isLt; omega)
      (by have := p.isLt; have := b.isLt; omega) r1 r2
    have hyp : y.state.val = p.val := by have := b.isLt; have := b'.isLt; omega
    refine source_unvis hr h0 y (by omega) (by omega) ?_ ?_ hvy
    · rw [hyp, ← hy1, ht, bit_set_ne _ _ _ _ (by omega) (by omega), show y.head - 2 = c.head - 3 by omega]
    · rw [hyp, ← hy2, ht, bit_set_ne _ _ _ _ (by omega) (by omega), show y.head = c.head - 1 by omega]
  · have := arrive_L M y c n c.head hyl hy e (by omega) rfl
    rw [hs] at this
    rw [this] at hzL; cases hzL

theorem fentL_unvis {n : Nat} {M : Machine n} {cfg : Nat → Config n} {t : Nat} (hbal : Balanced M)
    (hr : RunL M cfg t n) (h0 : (cfg 0).head ≤ 1 ∨ n ≤ (cfg 0).head) (p : Fin n) (b : Fin 2) (q' : Fin n) (w : Fin 2)
    (hδ : M.δ p (.work b) = some (q', .work w, .L)) (c : Config n) (hcl : c.tape.length = n)
    (hF : FentL M n p.val q'.val w.val c.head c.state.val (tapeNat c.tape) = true) : ¬ Vis cfg t c := by
  simp only [FentL, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hF
  obtain ⟨⟨⟨hs, h2⟩, hn⟩, ⟨⟨⟨hzR, hy1⟩, hw⟩, hy2⟩⟩ := hF
  apply unvis_allpred hr c (fun e => by rw [← e] at h0; omega)
  intro y hy hvy
  obtain ⟨hyl, hyh⟩ := vis_valid hr y hvy
  rcases step_moves M y c hy with e | e
  · have := arrive_R M y c n y.head hyl hy rfl (by omega) (by omega) e
    rw [show y.head - 1 = c.head - 2 by omega, hs] at this
    rw [this] at hzR; cases hzR
  · -- the left-moving predecessor is the source `(p, hv+1)`
    obtain ⟨b', w', hb', hδ', ht⟩ := stepL_shape M y c (by omega) (by omega) hy (by omega)
    have hw' : w'.val = w.val := by
      have := bit_set_eq y.tape (y.head - 1) w' (by omega)
      rw [← ht, show y.head - 1 = c.head by omega, hw] at this; exact this.symm
    have hww : w' = w := Fin.ext hw'
    subst hww
    have r1 := resL_of M y.state b' c.state w' hδ'
    have r2 := resL_of M p b q' w' hδ
    have hcq : c.state = q' := Fin.ext hs
    rw [hcq] at r1
    have he := resL_inj M hbal _ _ _ (by have := y.state.isLt; have := b'.isLt; omega)
      (by have := p.isLt; have := b.isLt; omega) r1 r2
    have hyp : y.state.val = p.val := by have := b.isLt; have := b'.isLt; omega
    refine source_unvis hr h0 y (by omega) (by omega) ?_ ?_ hvy
    · rw [hyp, ← hy1, ht, bit_set_ne _ _ _ _ (by omega) (by omega), show y.head - 2 = c.head - 1 by omega]
    · rw [hyp, ← hy2, ht, bit_set_ne _ _ _ _ (by omega) (by omega), show y.head = c.head + 1 by omega]

theorem fent_unvis {n : Nat} {M : Machine n} {cfg : Nat → Config n} {t : Nat} (hbal : Balanced M)
    (hr : RunL M cfg t n) (h0 : (cfg 0).head ≤ 1 ∨ n ≤ (cfg 0).head) (p : Fin n) (b : Fin 2) (c : Config n)
    (hcl : c.tape.length = n) (hF : FentE M p b c.head c.state.val (tapeNat c.tape) = true) :
    ¬ Vis cfg t c := by
  unfold FentE at hF
  split at hF
  · rename_i q' w hδ; exact fentR_unvis hbal hr h0 p b q' w hδ c hcl hF
  · rename_i q' w hδ; exact fentL_unvis hbal hr h0 p b q' w hδ c hcl hF
  · cases hF

end Stab

-- ===== (was N6F2.lean) =====
/-!
# n = 6 hand route, part 4d: family F2 (boundary sources on the halting-side cell `n`).

`FedE M X s`: some state `s' ≠ X` with a right signature (`a_{s'} ≥ 1`, the only states
that can stand on the right marker in a run halting there in `X`) has a right-marker entry
moving left into `s`.  `F2R M n X s x`: `s` is not `FedE` and `(s, n, x)` has no
right-moving predecessor (`¬ sigR(s, x_{n-2})`).
* `f2_unvis`: these configurations are unvisited (right-marker halt in `X`);
* `f2_cnt`: on cell `n`, inside the T5 predicate (`¬ intoR X`), their number is
  `[¬FedE s]·(2 - a_s)·(2 - i_s)·2^(n-2)` (`i_s` = entries of `s` moving right into `X`);
* `exists_unfed`: any balanced table with `a_X ≥ 1` has an unfed state with `a_s ≤ 1`
  (feeders ≤ #{a ≥ 1} - 1 < #{a ≤ 1}); `into_le1`: `a_X = 1` ⟹ `i_s ≤ 1`.
Hence F2 gains ≥ 2^(n-2) = 16 at n = 6 (`f2_gain`).
-/
namespace Stab
open DLBAParity DP017

def FedE {n : Nat} (M : Machine n) (X s : Nat) : Prop :=
  ∃ s' q' : Fin n, q'.val = s ∧ s'.val ≠ X ∧ 1 ≤ pr (sigR M) s'.val ∧ M.δ s' .rend = some (q', .rend, .L)

noncomputable def fedE {n : Nat} (M : Machine n) (X s : Nat) : Bool := by
  classical exact decide (FedE M X s)

theorem fedE_false {n : Nat} (M : Machine n) (X s : Nat) (h : fedE M X s = false) : ¬ FedE M X s := by
  unfold fedE at h; simpa using h

theorem fedE_true {n : Nat} (M : Machine n) (X s : Nat) (h : fedE M X s = true) : FedE M X s := by
  unfold fedE at h; simpa using h

noncomputable def F2R {n : Nat} (M : Machine n) (X s x : Nat) : Bool :=
  !sigR M (2 * s + bit x (n - 2)) && !fedE M X s

theorem f2_unvis {n : Nat} {M : Machine n} {cfg : Nat → Config n} {t : Nat} (hr : RunL M cfg t n)
    (h0 : (cfg 0).head ≤ n) (hn : 2 ≤ n) (hR : (cfg t).head = n + 1) (c : Config n) (hc : c.head = n)
    (hc0 : c ≠ cfg 0)
    (hF : F2R M (cfg t).state.val c.state.val (tapeNat c.tape) = true) : ¬ Vis cfg t c := by
  simp only [F2R, Bool.and_eq_true, Bool.not_eq_true'] at hF
  obtain ⟨hsig, hfed⟩ := hF
  have hnf := fedE_false M _ _ hfed
  apply unvis_allpred hr c hc0
  intro y hy hvy
  obtain ⟨hyl, hyh⟩ := vis_valid hr y hvy
  rcases step_moves M y c hy with e | e
  · have := arrive_R M y c n y.head hyl hy rfl (by omega) (by omega) e
    rw [show y.head - 1 = n - 2 by omega] at this
    rw [this] at hsig; cases hsig
  · have hδ := (pred_rmarker M y c (by omega) hy).1
    by_cases hX : y.state.val = (cfg t).state.val
    · have := marker_halt M (cfg t) y hr.halt (Fin.ext hX) (by omega)
        (by rw [hyl, hr.len t (Nat.le_refl t)]) (Or.inr (by rw [hr.len t (Nat.le_refl t)]; exact hR))
      rw [this] at hy; cases hy
    · by_cases ha : 1 ≤ pr (sigR M) y.state.val
      · exact hnf ⟨y.state, c.state, rfl, hX, ha, hδ⟩
      · refine unvis_allpred hr y (fun e' => by rw [← e'] at h0; omega) ?_ hvy
        intro z hz hvz
        obtain ⟨hzl, hzh⟩ := vis_valid hr z hvz
        rcases step_moves M z y hz with e' | e'
        · have := arrive_R M z y n z.head hzl hz rfl (by omega) (by omega) e'
          exact ha (pr_pos _ _ _ (bit_lt _ _) this)
        · omega

theorem not_pr (f : Nat → Bool) (s : Nat) : b2n (!f (2 * s)) + b2n (!f (2 * s + 1)) = 2 - pr f s := by
  unfold pr; cases f (2 * s) <;> cases f (2 * s + 1) <;> rfl

theorem f2_cnt {n : Nat} (M : Machine n) (X s : Nat) (hn : 2 ≤ n) :
    cnt (fun x => F2R M X s x && !intoR M X (2 * s + bit x (n - 1))) (2 ^ n) =
      b2n (!fedE M X s) * (2 - pr (sigR M) s) * (2 - pr (intoR M X) s) * 2 ^ (n - 2) := by
  have := cnt_bit2 (fun a c => (!sigR M (2 * s + a) && !fedE M X s) && !intoR M X (2 * s + c))
    n (n - 2) (n - 1) (by omega) (by omega)
  simp only [F2R]
  rw [this, ← not_pr, ← not_pr]
  congr 1
  simp only [Nat.add_zero]
  cases sigR M (2 * s) <;> cases sigR M (2 * s + 1) <;> cases fedE M X s <;>
    cases intoR M X (2 * s) <;> cases intoR M X (2 * s + 1) <;> rfl

theorem sumTo_b2n (f : Nat → Bool) : ∀ m, sumTo (fun s => b2n (f s)) m = cnt f m := by
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    show sumTo (fun s => b2n (f s)) m + b2n (f m) = cnt f m + (if f m then 1 else 0)
    rw [ih]; rfl

theorem cnt_pos_ex (f : Nat → Bool) : ∀ m, 0 < cnt f m → ∃ k, k < m ∧ f k = true := by
  intro m; induction m with
  | zero => intro h; simp [cnt] at h
  | succ m ih =>
    intro h; simp only [cnt] at h
    cases hf : f m
    · simp [hf] at h; obtain ⟨k, hk, hk'⟩ := ih h; exact ⟨k, by omega, hk'⟩
    · exact ⟨m, by omega, hf⟩

theorem exists_unfed {n : Nat} (M : Machine n) (hbal : Balanced M) (X : Nat) (hX : X < n)
    (haX : 1 ≤ pr (sigR M) X) :
    ∃ s, s < n ∧ pr (sigR M) s ≤ 1 ∧ fedE M X s = false := by
  classical
  let a := pr (sigR M)
  have ha2 : ∀ s, a s ≤ 2 := fun s => pr_le _ s
  let c0 := cnt (fun s => decide (a s = 0)) n
  let c1 := cnt (fun s => decide (a s = 1)) n
  let c2 := cnt (fun s => decide (a s = 2)) n
  have hpart : c0 + c1 + c2 = n := by
    have e : sumTo (fun s => b2n (decide (a s = 0)) + b2n (decide (a s = 1)) + b2n (decide (a s = 2))) n =
        sumTo (fun _ => 1) n := by
      apply sumTo_ext; intro s _
      have := ha2 s
      rcases (by omega : a s = 0 ∨ a s = 1 ∨ a s = 2) with h | h | h <;> simp [h, b2n]
    rw [sumTo_add, sumTo_add, sumTo_b2n, sumTo_b2n, sumTo_b2n, sumTo_const] at e
    simpa using e
  have hsum : c1 + 2 * c2 = n := by
    have e : sumTo a n = sumTo (fun s => b2n (decide (a s = 1)) + 2 * b2n (decide (a s = 2))) n := by
      apply sumTo_ext; intro s _
      have := ha2 s
      rcases (by omega : a s = 0 ∨ a s = 1 ∨ a s = 2) with h | h | h <;> simp [h, b2n]
    have hA : sumTo a n = n := by rw [sum_pr]; exact hbal.1
    rw [sumTo_add, sumTo_b2n] at e
    have e2 : sumTo (fun s => 2 * b2n (decide (a s = 2))) n = 2 * c2 := by
      rw [show (fun s => 2 * b2n (decide (a s = 2))) = (fun s => b2n (decide (a s = 2)) * 2) by
        funext s; omega, sumTo_mul_right, sumTo_b2n]; omega
    omega
  have hle1 : cnt (fun s => decide (a s ≤ 1)) n = c0 + c1 := by
    have e : sumTo (fun s => b2n (decide (a s ≤ 1))) n =
        sumTo (fun s => b2n (decide (a s = 0)) + b2n (decide (a s = 1))) n := by
      apply sumTo_ext; intro s _
      have := ha2 s
      rcases (by omega : a s = 0 ∨ a s = 1 ∨ a s = 2) with h | h | h <;> simp [h, b2n]
    rw [sumTo_add, sumTo_b2n, sumTo_b2n, sumTo_b2n] at e
    exact e
  have hfeed : cnt (fun s => decide (s ≠ X ∧ 1 ≤ a s)) n + 1 = c1 + c2 := by
    have h1 := cnt_single X n
    rw [if_pos hX] at h1
    have e : sumTo (fun s => b2n (decide (s ≠ X ∧ 1 ≤ a s)) + b2n (decide (s = X))) n =
        sumTo (fun s => b2n (decide (a s = 1)) + b2n (decide (a s = 2))) n := by
      apply sumTo_ext; intro s _
      have := ha2 s
      have hX1 : 1 ≤ a X := haX
      by_cases hs : s = X
      · subst hs
        rcases (by omega : a s = 1 ∨ a s = 2) with h | h <;> simp [h, b2n]
      · rcases (by omega : a s = 0 ∨ a s = 1 ∨ a s = 2) with h | h | h <;> simp [h, b2n, hs]
    rw [sumTo_add, sumTo_add, sumTo_b2n, sumTo_b2n, sumTo_b2n, sumTo_b2n] at e
    omega
  -- pigeonhole: fed states with `a ≤ 1` inject into the feeders
  let rr : Nat → Option Nat := fun e =>
    if h : e < n then
      (match M.δ ⟨e, h⟩ .rend with
       | some (q', .rend, .L) => if e ≠ X ∧ 1 ≤ a e then some q'.val else none
       | _ => none)
    else none
  have hpig : cnt (fun s => fedE M X s && decide (a s ≤ 1)) n ≤ cnt (fun s => decide (s ≠ X ∧ 1 ≤ a s)) n := by
    calc cnt (fun s => fedE M X s && decide (a s ≤ 1)) n ≤ cnt (fun e => (rr e).isSome) n := by
          apply cnt_image
          intro k hk hf
          simp only [Bool.and_eq_true] at hf
          obtain ⟨s', q', hq', hsX, hsa, hδ⟩ := fedE_true M X k hf.1
          refine ⟨s'.val, s'.isLt, ?_⟩
          simp only [rr, dif_pos s'.isLt]
          have : (⟨s'.val, s'.isLt⟩ : Fin n) = s' := rfl
          rw [this, hδ]
          have : ¬ a s'.val = 0 := by show ¬ pr (sigR M) s'.val = 0; omega
          simp [hsX, hq', this]
      _ ≤ _ := by
          apply cnt_mono_pred
          intro e he
          simp only [rr] at he
          split at he
          · split at he
            · split at he
              · simpa using (by assumption : e ≠ X ∧ 1 ≤ a e)
              · simp at he
            · simp at he
          · simp at he
  have hsplit := cnt_split_and (fun s => decide (a s ≤ 1)) (fedE M X) n
  obtain ⟨s, hs, hf⟩ := cnt_pos_ex (fun s => decide (a s ≤ 1) && !fedE M X s) n (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hf
  exact ⟨s, hs, hf.1, hf.2⟩

theorem into_le1 {n : Nat} (M : Machine n) (hbal : Balanced M) (X : Nat) (haX : pr (sigR M) X = 1)
    (s : Nat) (hs : s < n) : pr (intoR M X) s ≤ 1 := by
  unfold pr
  cases h0 : intoR M X (2 * s) <;> cases h1 : intoR M X (2 * s + 1) <;> simp [b2n]
  exfalso
  unfold intoR at h0 h1
  rcases e0 : resR M (2 * s) with _ | k0 <;> rw [e0] at h0 <;> simp at h0
  rcases e1 : resR M (2 * s + 1) with _ | k1 <;> rw [e1] at h1 <;> simp at h1
  have hne : k0 ≠ k1 := by
    intro e; subst e
    have := resR_inj M hbal _ _ _ (by omega) (by omega) e0 e1; omega
  have s0 : sigR M k0 = true := by simp [sigR]; exact ⟨2 * s, by omega, e0⟩
  have s1 : sigR M k1 = true := by simp [sigR]; exact ⟨2 * s + 1, by omega, e1⟩
  have : pr (sigR M) X = 2 := by
    unfold pr
    rcases (by omega : k0 = 2 * X ∧ k1 = 2 * X + 1 ∨ k0 = 2 * X + 1 ∧ k1 = 2 * X) with ⟨a, b⟩ | ⟨a, b⟩
    · subst a b; simp [s0, s1, b2n]
    · rw [a] at s0; rw [b] at s1; simp [s0, s1, b2n]
  omega

/-- **F2 gain**: right-marker halt with `a_X = 1`: the boundary sources inside the T5
predicate on cell `n` number at least `2^(n-2)`. -/
theorem f2_gain {n : Nat} (M : Machine n) (hbal : Balanced M) (hn : 2 ≤ n) (X : Nat) (hX : X < n)
    (haX : pr (sigR M) X = 1) :
    2 ^ (n - 2) ≤ sumTo (fun s => cnt (fun x => F2R M X s x && !intoR M X (2 * s + bit x (n - 1))) (2 ^ n)) n := by
  obtain ⟨s, hs, ha, hf⟩ := exists_unfed M hbal X hX (by omega)
  have hi := into_le1 M hbal X haX s hs
  have := sumTo_term (fun s => cnt (fun x => F2R M X s x && !intoR M X (2 * s + bit x (n - 1))) (2 ^ n)) s n hs
  rw [f2_cnt M X s hn, hf] at this
  have h1 : 1 ≤ 2 - pr (sigR M) s := by omega
  have h2 : 1 ≤ 2 - pr (intoR M X) s := by omega
  have h3 := Nat.mul_le_mul h1 h2
  have h4 := Nat.mul_le_mul_right (2 ^ (n - 2)) h3
  simp only [b2n, Bool.not_false, ite_true, Nat.one_mul] at this
  simp only [Nat.one_mul] at h4
  omega

end Stab

-- ===== (was N6Cls1.lean) =====
/-!
# n = 6 hand route, part 4e: counting F1 per entry, and class 1 closed.

* `fentR_cnt`, `fentL_cnt`: per cell, `#F1(entry) = (2-a_p)(2-b_p)(2-opp_{q'})·2^(n-4)`.
* `fent_disj`: families of distinct entries are disjoint (balanced);
  `fent_Q`: they lie inside the T5 predicate.
* `entry_def`: every entry of a balanced table is a work move.
* `fent_total6`: n = 6, `W_p ≥ 1`, target with `opp ≤ 1` ⟹ ≥ 12 configurations.
* `n6_cls1`: class 1 (two (1,1) states X, Z; the rest pure), right-marker halt in X:
  `t ≤ 2433` (gain F1 ≥ 48 + F2 ≥ 16 over T5's 2497).
-/
namespace Stab
open DLBAParity DP017

theorem b2n_eqw (w : Nat) (hw : w < 2) : b2n (decide (0 = w)) + b2n (decide (1 = w)) = 1 := by
  rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl <;> rfl

theorem not_pr0 (f : Nat → Bool) (s : Nat) : b2n (!f (2 * s + 0)) + b2n (!f (2 * s + 1)) = 2 - pr f s := by
  rw [Nat.add_zero]; exact not_pr f s

theorem fentR_cnt {q : Nat} (M : Machine q) (n p q' w hv : Nat) (hw : w < 2) (h3 : 3 ≤ hv)
    (hn : hv + 1 ≤ n) :
    cnt (FentR M n p q' w hv q') (2 ^ n) =
      (2 - pr (sigR M) p) * (2 - pr (sigL M) p) * (2 - pr (sigL M) q') * 2 ^ (n - 4) := by
  obtain ⟨j, rfl⟩ : ∃ j, hv = j + 3 := ⟨hv - 3, by omega⟩
  have e : ∀ x, FentR M n p q' w (j + 3) q' x =
      ((fun a => !sigR M (2 * p + a)) (bit x j) && (fun a => decide (a = w)) (bit x (j + 1)) &&
        (fun a => !sigL M (2 * p + a)) (bit x (j + 2)) && (fun a => !sigL M (2 * q' + a)) (bit x (j + 3))) := by
    intro x
    simp only [FentR, show j + 3 - 3 = j by omega, show j + 3 - 2 = j + 1 by omega,
      show j + 3 - 1 = j + 2 by omega, decide_true, Bool.true_and, show 3 ≤ j + 3 by omega,
      show j + 3 + 1 ≤ n from hn]
  refine (cnt_ext _ _ _ (fun x _ => e x)).trans ((cnt_prod4 (fun a => !sigR M (2 * p + a))
    (fun a => decide (a = w)) (fun a => !sigL M (2 * p + a)) (fun a => !sigL M (2 * q' + a)) n j
    (by omega)).trans ?_)
  simp only [Nat.add_zero]
  rw [not_pr, not_pr, not_pr, b2n_eqw w hw, Nat.mul_one]

theorem fentL_cnt {q : Nat} (M : Machine q) (n p q' w hv : Nat) (hw : w < 2) (h2 : 2 ≤ hv)
    (hn : hv + 2 ≤ n) :
    cnt (FentL M n p q' w hv q') (2 ^ n) =
      (2 - pr (sigR M) q') * (2 - pr (sigR M) p) * (2 - pr (sigL M) p) * 2 ^ (n - 4) := by
  obtain ⟨j, rfl⟩ : ∃ j, hv = j + 2 := ⟨hv - 2, by omega⟩
  have e : ∀ x, FentL M n p q' w (j + 2) q' x =
      ((fun a => !sigR M (2 * q' + a)) (bit x j) && (fun a => !sigR M (2 * p + a)) (bit x (j + 1)) &&
        (fun a => decide (a = w)) (bit x (j + 2)) && (fun a => !sigL M (2 * p + a)) (bit x (j + 3))) := by
    intro x
    simp only [FentL, show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega,
      show j + 2 + 1 = j + 3 by omega, decide_true, Bool.true_and, show 2 ≤ j + 2 by omega,
      show j + 2 + 2 ≤ n from hn]
  refine (cnt_ext _ _ _ (fun x _ => e x)).trans ((cnt_prod4 (fun a => !sigR M (2 * q' + a))
    (fun a => !sigR M (2 * p + a)) (fun a => decide (a = w)) (fun a => !sigL M (2 * p + a)) n j
    (by omega)).trans ?_)
  simp only [Nat.add_zero]
  rw [not_pr, not_pr, not_pr, b2n_eqw w hw, Nat.mul_one]

/-- Every work entry of a balanced table is a work move. -/
theorem entry_def {n : Nat} (M : Machine n) (hbal : Balanced M) (p : Fin n) (b : Fin 2) :
    ∃ (q' : Fin n) (w : Fin 2) (d : Dir), M.δ p (.work b) = some (q', .work w, d) := by
  have h := bal_entries M hbal (2 * p.val + b.val) (by have := p.isLt; have := b.isLt; omega)
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [resR_eq] at h
    rcases hr : rawR (M.δ p (.work b)) with _ | r
    · rw [hr] at h; cases h
    · obtain ⟨q', w, hδ, _⟩ := rawR_some _ r hr; exact ⟨q', w, .R, hδ⟩
  · rw [resL_eq] at h
    rcases hr : rawL (M.δ p (.work b)) with _ | r
    · rw [hr] at h; cases h
    · obtain ⟨q', w, hδ, _⟩ := rawL_some _ r hr; exact ⟨q', w, .L, hδ⟩

theorem fentE_R {n : Nat} (M : Machine n) (p : Fin n) (b : Fin 2) (q' : Fin n) (w : Fin 2)
    (hδ : M.δ p (.work b) = some (q', .work w, .R)) (hv s x : Nat) :
    FentE M p b hv s x = FentR M n p.val q'.val w.val hv s x := by
  unfold FentE; rw [hδ]

theorem fentE_L {n : Nat} (M : Machine n) (p : Fin n) (b : Fin 2) (q' : Fin n) (w : Fin 2)
    (hδ : M.δ p (.work b) = some (q', .work w, .L)) (hv s x : Nat) :
    FentE M p b hv s x = FentL M n p.val q'.val w.val hv s x := by
  unfold FentE; rw [hδ]

/-- Families of distinct entries are disjoint. -/
theorem fent_disj {n : Nat} (M : Machine n) (hbal : Balanced M) (p p' : Fin n) (b b' : Fin 2)
    (hne : 2 * p.val + b.val ≠ 2 * p'.val + b'.val) (hv s x : Nat) :
    ¬ (FentE M p b hv s x = true ∧ FentE M p' b' hv s x = true) := by
  rintro ⟨h1, h2⟩
  obtain ⟨q1, w1, d1, hδ1⟩ := entry_def M hbal p b
  obtain ⟨q2, w2, d2, hδ2⟩ := entry_def M hbal p' b'
  have i1 : 2 * p.val + b.val < 2 * n := by have := p.isLt; have := b.isLt; omega
  have i2 : 2 * p'.val + b'.val < 2 * n := by have := p'.isLt; have := b'.isLt; omega
  cases d1 <;> cases d2
  · rw [fentE_L M p b q1 w1 hδ1] at h1; rw [fentE_L M p' b' q2 w2 hδ2] at h2
    simp only [FentL, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    have hq : q1.val = q2.val := by omega
    have hw : w1.val = w2.val := by omega
    have r1 := resL_of M p b q1 w1 hδ1
    have r2 := resL_of M p' b' q2 w2 hδ2
    rw [hq, hw] at r1
    exact hne (resL_inj M hbal _ _ _ i1 i2 r1 r2)
  · rw [fentE_L M p b q1 w1 hδ1] at h1; rw [fentE_R M p' b' q2 w2 hδ2] at h2
    simp only [FentL, FentR, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1 h2
    have hs := sigL_of M p b q1 w1 hδ1
    have hq : q1.val = q2.val := by omega
    rw [hq, ← h1.2.1.2] at hs
    rw [hs] at h2; simp at h2
  · rw [fentE_R M p b q1 w1 hδ1] at h1; rw [fentE_L M p' b' q2 w2 hδ2] at h2
    simp only [FentL, FentR, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1 h2
    have hs := sigL_of M p' b' q2 w2 hδ2
    have hq : q1.val = q2.val := by omega
    rw [← hq, ← h2.2.1.2] at hs
    rw [hs] at h1; simp at h1
  · rw [fentE_R M p b q1 w1 hδ1] at h1; rw [fentE_R M p' b' q2 w2 hδ2] at h2
    simp only [FentR, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    have hq : q1.val = q2.val := by omega
    have hw : w1.val = w2.val := by omega
    have r1 := resR_of M p b q1 w1 hδ1
    have r2 := resR_of M p' b' q2 w2 hδ2
    rw [hq, hw] at r1
    exact hne (resR_inj M hbal _ _ _ i1 i2 r1 r2)

/-- F1 configurations are on cells `2 … n-1` and inside the T5 predicate. -/
theorem fent_Q {n : Nat} (M : Machine n) (p : Fin n) (b : Fin 2) (X hv s x : Nat)
    (h : FentE M p b hv s x = true) : hv + 1 ≤ n ∧ QbR M n X hv s x = true := by
  unfold FentE at h
  split at h
  · rename_i q' w hδ
    simp only [FentR, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨by omega, ?_⟩
    rw [QbR_mid M n X hv s x (by omega) (by omega)]
    have := sigR_of M p b q' w hδ
    rw [h.1.1.1, h.2.1.1.2]; simp [this]
  · rename_i q' w hδ
    simp only [FentL, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨by omega, ?_⟩
    rw [QbR_mid M n X hv s x (by omega) (by omega)]
    have := sigL_of M p b q' w hδ
    rw [h.1.1.1, h.2.1.2]; simp [this]
  · cases h

theorem sumTo8 (f : Nat → Nat) : sumTo f 8 = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [sumTo]

/-- Per entry, n = 6: at least `12` F1 configurations when `W_p ≥ 1` and the target has at
most one signature in the opposite direction. -/
theorem fent_total6 (M : Machine 6) (hbal : Balanced M) (p : Fin 6) (b : Fin 2)
    (hWp : 1 ≤ (2 - pr (sigR M) p.val) * (2 - pr (sigL M) p.val))
    (hopp : ∀ (q' : Fin 6) (w : Fin 2),
      (M.δ p (.work b) = some (q', .work w, .R) → pr (sigL M) q'.val ≤ 1) ∧
      (M.δ p (.work b) = some (q', .work w, .L) → pr (sigR M) q'.val ≤ 1)) :
    12 ≤ sumTo (fun hv => sumTo (fun s => cnt (FentE M p b hv s) (2 ^ 6)) 6) 8 := by
  obtain ⟨q', w, d, hδ⟩ := entry_def M hbal p b
  rw [sumTo8]
  have hterm : ∀ hv, cnt (FentE M p b hv q'.val) (2 ^ 6) ≤ sumTo (fun s => cnt (FentE M p b hv s) (2 ^ 6)) 6 :=
    fun hv => sumTo_term (fun s => cnt (FentE M p b hv s) (2 ^ 6)) q'.val 6 q'.isLt
  cases d
  · have ho := (hopp q' w).2 hδ
    have hc : ∀ hv, 2 ≤ hv → hv + 2 ≤ 6 → 4 ≤ cnt (FentE M p b hv q'.val) (2 ^ 6) := by
      intro hv h2 h6
      rw [cnt_ext _ _ _ (fun x _ => fentE_L M p b q' w hδ hv q'.val x),
        fentL_cnt M 6 p.val q'.val w.val hv w.isLt h2 h6]
      have k : 1 ≤ 2 - pr (sigR M) q'.val := by omega
      have k2 := Nat.mul_le_mul k hWp
      have k3 : (2 - pr (sigR M) ↑q') * (2 - pr (sigR M) ↑p) * (2 - pr (sigL M) ↑p) =
          (2 - pr (sigR M) ↑q') * ((2 - pr (sigR M) ↑p) * (2 - pr (sigL M) ↑p)) := Nat.mul_assoc _ _ _
      show 4 ≤ _ * 2 ^ 2
      rw [k3]; simp only [Nat.one_mul] at k2
      have := Nat.mul_le_mul_right (2 ^ 2) k2
      simpa using this
    have := hc 2 (by omega) (by omega); have := hc 3 (by omega) (by omega); have := hc 4 (by omega) (by omega)
    have := hterm 2; have := hterm 3; have := hterm 4
    omega
  · have ho := (hopp q' w).1 hδ
    have hc : ∀ hv, 3 ≤ hv → hv + 1 ≤ 6 → 4 ≤ cnt (FentE M p b hv q'.val) (2 ^ 6) := by
      intro hv h3 h6
      rw [cnt_ext _ _ _ (fun x _ => fentE_R M p b q' w hδ hv q'.val x),
        fentR_cnt M 6 p.val q'.val w.val hv w.isLt h3 h6]
      have k : 1 ≤ 2 - pr (sigL M) q'.val := by omega
      have k2 := Nat.mul_le_mul hWp k
      show 4 ≤ _ * 2 ^ 2
      simp only [Nat.one_mul] at k2
      have := Nat.mul_le_mul_right (2 ^ 2) k2
      simpa using this
    have := hc 3 (by omega) (by omega); have := hc 4 (by omega) (by omega); have := hc 5 (by omega) (by omega)
    have := hterm 3; have := hterm 4; have := hterm 5
    omega

theorem b2n_or5 (f1 f2 f3 f4 g q : Bool)
    (d12 : ¬ (f1 = true ∧ f2 = true)) (d13 : ¬ (f1 = true ∧ f3 = true)) (d14 : ¬ (f1 = true ∧ f4 = true))
    (d23 : ¬ (f2 = true ∧ f3 = true)) (d24 : ¬ (f2 = true ∧ f4 = true)) (d34 : ¬ (f3 = true ∧ f4 = true))
    (q1 : f1 = true → q = true) (q2 : f2 = true → q = true) (q3 : f3 = true → q = true)
    (q4 : f4 = true → q = true)
    (g1 : f1 = true → g = false) (g2 : f2 = true → g = false) (g3 : f3 = true → g = false)
    (g4 : f4 = true → g = false) :
    b2n ((f1 || f2 || f3 || f4 || g) && q) = b2n f1 + b2n f2 + b2n f3 + b2n f4 + b2n (g && q) := by
  revert d12 d13 d14 d23 d24 d34 q1 q2 q3 q4 g1 g2 g3 g4
  cases f1 <;> cases f2 <;> cases f3 <;> cases f4 <;> cases g <;> cases q <;> simp [b2n]

/-- In class 1, a state with a right (left) signature has at most one left (right) signature. -/
theorem cls1_opp {n : Nat} (M : Machine n) (X Z : Nat)
    (hbX : pr (sigL M) X = 1) (haX : pr (sigR M) X = 1) (haZ : pr (sigR M) Z = 1) (hbZ : pr (sigL M) Z = 1)
    (hop : OthersPure (pr (sigR M)) (pr (sigL M)) n X Z) (q' : Nat) (hq : q' < n) :
    (1 ≤ pr (sigR M) q' → pr (sigL M) q' ≤ 1) ∧ (1 ≤ pr (sigL M) q' → pr (sigR M) q' ≤ 1) := by
  by_cases e1 : q' = X
  · subst e1; omega
  by_cases e2 : q' = Z
  · subst e2; omega
  rcases hop q' hq e1 e2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- **Class 1 closed.** Balanced 6-state table halting on the right marker in a `(1,1)`
state `X`, a second `(1,1)` state `Z`, all other states pure: `t ≤ 2433`. -/
theorem n6_cls1 (M : Machine 6) (t : Nat) (hbal : Balanced M)
    (hh : HaltsAt M (bbStart 6 (by decide)) t)
    (hR : (cfgOf M (bbStart 6 (by decide)) t).head = 7) (Z : Nat) (hZ : Z < 6)
    (hXZ : (cfgOf M (bbStart 6 (by decide)) t).state.val ≠ Z)
    (haX : pr (sigR M) (cfgOf M (bbStart 6 (by decide)) t).state.val = 1)
    (hbX : pr (sigL M) (cfgOf M (bbStart 6 (by decide)) t).state.val = 1)
    (haZ : pr (sigR M) Z = 1) (hbZ : pr (sigL M) Z = 1)
    (hop : OthersPure (pr (sigR M)) (pr (sigL M)) 6 (cfgOf M (bbStart 6 (by decide)) t).state.val Z) :
    t ≤ 2433 := by
  obtain ⟨hr, h0⟩ := runL_bb 6 (by decide) M t hh
  have h0' : (cfgOf M (bbStart 6 (by decide)) 0).head = 1 := by rw [h0]; rfl
  generalize hcfg : cfgOf M (bbStart 6 (by decide)) = cfg at hr h0' hR hXZ haX hbX hop
  let pX : Fin 6 := (cfg t).state
  let pZ : Fin 6 := ⟨Z, hZ⟩
  let X := pX.val
  let G6 : Nat → Nat → Nat → Bool := fun hv s x => decide (hv = 6) && F2R M X s x
  let E : Nat → Nat → Nat → Bool := fun hv s x =>
    FentE M pX 0 hv s x || FentE M pX 1 hv s x || FentE M pZ 0 hv s x || FentE M pZ 1 hv s x || G6 hv s x
  have hE : ∀ c, Vis cfg t c → E c.head c.state.val (tapeNat c.tape) = false := by
    intro c hv
    obtain ⟨hcl, _⟩ := vis_valid hr c hv
    cases hEc : E c.head c.state.val (tapeNat c.tape)
    · rfl
    · exfalso
      simp only [E, G6, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hEc
      rcases hEc with (((h | h) | h) | h) | ⟨h6, h⟩
      · exact fent_unvis hbal hr (Or.inl (by omega)) pX 0 c hcl h hv
      · exact fent_unvis hbal hr (Or.inl (by omega)) pX 1 c hcl h hv
      · exact fent_unvis hbal hr (Or.inl (by omega)) pZ 0 c hcl h hv
      · exact fent_unvis hbal hr (Or.inl (by omega)) pZ 1 c hcl h hv
      · exact f2_unvis hr (by omega) (by decide) hR c h6 (fun e => by rw [← e] at h0'; omega) h hv
  have hT := t5_ext 6 (by decide) (by decide) M t hbal hh (by rw [hcfg]; exact hR) E (by rw [hcfg]; exact hE)
  rw [hcfg] at hT
  have haX' : pr (sigR M) X = 1 := haX
  have hbX' : pr (sigL M) X = 1 := hbX
  have hT' : t + pr (sigR M) X * 2 ^ 6 + (6 - 2) * 2 ^ (6 - 2) * sumTo (Wq M) 6 +
      sumTo (fun hv => sumTo (fun s => cnt (fun x => E hv s x && QbR M 6 X hv s x) (2 ^ 6)) 6) 8 ≤
      6 * (6 + 1) * 2 ^ 6 + 1 := hT
  -- W ≥ 2
  have hW : 2 ≤ sumTo (Wq M) 6 :=
    sumW_ge2 (pr (sigR M)) (pr (sigL M)) 6 (fun s _ => pr_le _ s) (fun s _ => pr_le _ s)
      (by rw [sum_pr]; exact hbal.1) (by rw [sum_pr]; exact hbal.2) (by decide) X pX.isLt
      (by omega)
  -- the gain
  have hne : ∀ (b b' : Fin 2) (p p' : Fin 6), (p = pX ∨ p = pZ) → (p' = pX ∨ p' = pZ) →
      (p ≠ p' ∨ b ≠ b') → 2 * p.val + b.val ≠ 2 * p'.val + b'.val := by
    intro b b' p p' hp hp' hd
    have hXZ' : pX.val ≠ pZ.val := hXZ
    rcases hd with hd | hd
    · have : p.val ≠ p'.val := fun e => hd (Fin.ext e)
      have := b.isLt; have := b'.isLt
      rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl <;> omega
    · have : b.val ≠ b'.val := fun e => hd (Fin.ext e)
      have := b.isLt; have := b'.isLt; omega
  have dsj : ∀ (p p' : Fin 6) (b b' : Fin 2), (p = pX ∨ p = pZ) → (p' = pX ∨ p' = pZ) →
      (p ≠ p' ∨ b ≠ b') → ∀ hv s x, ¬ (FentE M p b hv s x = true ∧ FentE M p' b' hv s x = true) :=
    fun p p' b b' hp hp' hd hv s x => fent_disj M hbal p p' b b' (hne b b' p p' hp hp' hd) hv s x
  have hXZf : pX ≠ pZ := fun e => hXZ (congrArg Fin.val e)
  have hpt : ∀ hv s, cnt (fun x => E hv s x && QbR M 6 X hv s x) (2 ^ 6) =
      cnt (FentE M pX 0 hv s) (2 ^ 6) + cnt (FentE M pX 1 hv s) (2 ^ 6) + cnt (FentE M pZ 0 hv s) (2 ^ 6) +
        cnt (FentE M pZ 1 hv s) (2 ^ 6) + cnt (fun x => G6 hv s x && QbR M 6 X hv s x) (2 ^ 6) := by
    intro hv s
    simp only [← sumTo_b2n, ← sumTo_add]
    apply sumTo_ext; intro x _
    have d01 : (0 : Fin 2) ≠ 1 := by decide
    apply b2n_or5
    · exact dsj pX pX 0 1 (Or.inl rfl) (Or.inl rfl) (Or.inr d01) hv s x
    · exact dsj pX pZ 0 0 (Or.inl rfl) (Or.inr rfl) (Or.inl hXZf) hv s x
    · exact dsj pX pZ 0 1 (Or.inl rfl) (Or.inr rfl) (Or.inl hXZf) hv s x
    · exact dsj pX pZ 1 0 (Or.inl rfl) (Or.inr rfl) (Or.inl hXZf) hv s x
    · exact dsj pX pZ 1 1 (Or.inl rfl) (Or.inr rfl) (Or.inl hXZf) hv s x
    · exact dsj pZ pZ 0 1 (Or.inr rfl) (Or.inr rfl) (Or.inr d01) hv s x
    all_goals first
      | (intro h; exact (fent_Q M _ _ X hv s x h).2)
      | (intro h; have := (fent_Q M _ _ X hv s x h).1; simp [G6]; omega)
  have hG : sumTo (fun hv => sumTo (fun s => cnt (fun x => E hv s x && QbR M 6 X hv s x) (2 ^ 6)) 6) 8 =
      sumTo (fun hv => sumTo (fun s => cnt (FentE M pX 0 hv s) (2 ^ 6)) 6) 8 +
      sumTo (fun hv => sumTo (fun s => cnt (FentE M pX 1 hv s) (2 ^ 6)) 6) 8 +
      sumTo (fun hv => sumTo (fun s => cnt (FentE M pZ 0 hv s) (2 ^ 6)) 6) 8 +
      sumTo (fun hv => sumTo (fun s => cnt (FentE M pZ 1 hv s) (2 ^ 6)) 6) 8 +
      sumTo (fun hv => sumTo (fun s => cnt (fun x => G6 hv s x && QbR M 6 X hv s x) (2 ^ 6)) 6) 8 := by
    simp only [hpt, sumTo_add]
  have hopp : ∀ (p : Fin 6) (b : Fin 2) (q' : Fin 6) (w : Fin 2),
      (M.δ p (.work b) = some (q', .work w, .R) → pr (sigL M) q'.val ≤ 1) ∧
      (M.δ p (.work b) = some (q', .work w, .L) → pr (sigR M) q'.val ≤ 1) := by
    intro p b q' w
    have hc := cls1_opp M X Z hbX' haX' haZ hbZ hop q'.val q'.isLt
    constructor
    · intro hδ; exact hc.1 (pr_pos _ _ w.val w.isLt (sigR_of M p b q' w hδ))
    · intro hδ; exact hc.2 (pr_pos _ _ w.val w.isLt (sigL_of M p b q' w hδ))
  have t1 := fent_total6 M hbal pX 0 (by show 1 ≤ (2 - pr (sigR M) X) * (2 - pr (sigL M) X); rw [haX', hbX']; decide) (hopp pX 0)
  have t2 := fent_total6 M hbal pX 1 (by show 1 ≤ (2 - pr (sigR M) X) * (2 - pr (sigL M) X); rw [haX', hbX']; decide) (hopp pX 1)
  have t3 := fent_total6 M hbal pZ 0 (by show 1 ≤ (2 - pr (sigR M) Z) * (2 - pr (sigL M) Z); rw [haZ, hbZ]; decide) (hopp pZ 0)
  have t4 := fent_total6 M hbal pZ 1 (by show 1 ≤ (2 - pr (sigR M) Z) * (2 - pr (sigL M) Z); rw [haZ, hbZ]; decide) (hopp pZ 1)
  have t5 : 16 ≤ sumTo (fun hv => sumTo (fun s => cnt (fun x => G6 hv s x && QbR M 6 X hv s x) (2 ^ 6)) 6) 8 := by
    have k := sumTo_term (fun hv => sumTo (fun s => cnt (fun x => G6 hv s x && QbR M 6 X hv s x) (2 ^ 6)) 6) 6 8
      (by decide)
    have e : sumTo (fun s => cnt (fun x => G6 6 s x && QbR M 6 X 6 s x) (2 ^ 6)) 6 =
        sumTo (fun s => cnt (fun x => F2R M X s x && !intoR M X (2 * s + bit x (6 - 1))) (2 ^ 6)) 6 := by
      apply sumTo_ext; intro s _; apply cnt_ext; intro x _
      rw [QbR_n M 6 X s x (by decide)]; simp [G6]
    have := f2_gain M hbal (by decide) X pX.isLt haX'
    rw [e] at k
    simp only [show (2 : Nat) ^ (6 - 2) = 16 by rfl] at this
    omega
  rw [hG, haX'] at hT'
  simp only [show (2 : Nat) ^ 6 = 64 by rfl, show (6 : Nat) - 2 = 4 by rfl,
    show (2 : Nat) ^ 4 = 16 by rfl] at hT' t1 t2 t3 t4 t5
  omega

end Stab

-- ===== (was N6Main.lean) =====
/-!
# n = 6 hand route, part 5: what is left after T5 + b_X + classes + class 1.

`n6_right`: a balanced 6-state table with an impure state, halting on the RIGHT marker,
either halts within 2433 steps, or it is in class 3 with the halting state `X` the
`(1,0)` state `P` or the `(1,2)` state `Q` (and `W = 2`, `a_X = 1`).  The class-3 case is
the open plug (to be closed with `t5_ext` + a family `E`, see NOTES.md).
-/
namespace Stab
open DLBAParity DP017

theorem n6_right (M : Machine 6) (t : Nat) (hbal : Balanced M) (himp : ∃ s, s < 6 ∧ ¬ Pure M s)
    (hh : HaltsAt M (bbStart 6 (by decide)) t)
    (hR : (cfgOf M (bbStart 6 (by decide)) t).head = 7) :
    t ≤ 2433 ∨
    (sumTo (Wq M) 6 = 2 ∧ pr (sigR M) (cfgOf M (bbStart 6 (by decide)) t).state.val = 1 ∧
      ∃ P Q, P < 6 ∧ Q < 6 ∧ P ≠ Q ∧ pr (sigR M) P = 1 ∧ pr (sigL M) P = 0 ∧
        pr (sigR M) Q = 1 ∧ pr (sigL M) Q = 2 ∧ OthersPure (pr (sigR M)) (pr (sigL M)) 6 P Q ∧
        ((cfgOf M (bbStart 6 (by decide)) t).state.val = P ∨ (cfgOf M (bbStart 6 (by decide)) t).state.val = Q)) := by
  have hB : haltB M (cfgOf M (bbStart 6 (by decide)) t) = pr (sigR M) (cfgOf M (bbStart 6 (by decide)) t).state.val := by
    unfold haltB; rw [if_neg (by omega)]
  have hB1 := (t5_genb 6 (by decide) (by decide) M t hbal hh).1
  rcases t5_n6 M t hbal himp hh with h | ⟨hW, hb⟩
  · exact Or.inl h
  · rw [hB] at hb hB1
    have haX : pr (sigR M) (cfgOf M (bbStart 6 (by decide)) t).state.val = 1 := by omega
    rcases w2_right1 M (by decide) hbal hW _ (cfgOf M (bbStart 6 (by decide)) t).state.isLt haX with
      ⟨Z, hZ, hXZ, h1, h2, h3, h4, hop⟩ | ⟨P, Q, hP, hQ, hPQ, h1, h2, h3, h4, hop, hX⟩
    · exact Or.inl (n6_cls1 M t hbal hh hR Z hZ hXZ h1 h2 h3 h4 hop)
    · exact Or.inr ⟨hW, haX, P, Q, hP, hQ, hPQ, h1, h2, h3, h4, hop, hX⟩

end Stab

-- ===== (was N6Gen5.lean) =====
/-!
# n = 6 hand route, part 6a: T5 plug with five disjoint families, and generic gain tools.

* `Gn6 M X F` = Σ_hv Σ_s #{x : F hv s x ∧ QbR hv s x}  (the gain of a family F at n = 6).
* `t5_ext5`: five families, each unvisited, pointwise at most one true:
  t + a_X·64 + 64·W + Σ Gn6 Fi ≤ 2689.
* `unvis_d2R`: a configuration two right steps before a right-marker halt in X is visited
  only as `cfg (t-2)` (depth-2 sink-tree nodes, "minus one").
* `get_of_bit`, `cnt_minus1`, `fent_total6g`, `f2_gain2`.
-/
namespace Stab
open DLBAParity DP017

def Gn6 (M : Machine 6) (X : Nat) (F : Nat → Nat → Nat → Bool) : Nat :=
  sumTo (fun hv => sumTo (fun s => cnt (fun x => F hv s x && QbR M 6 X hv s x) (2 ^ 6)) 6) 8

theorem b2n_or5' (f1 f2 f3 f4 f5 q : Bool)
    (h : b2n f1 + b2n f2 + b2n f3 + b2n f4 + b2n f5 ≤ 1) :
    b2n ((f1 || f2 || f3 || f4 || f5) && q) =
      b2n (f1 && q) + b2n (f2 && q) + b2n (f3 && q) + b2n (f4 && q) + b2n (f5 && q) := by
  revert h
  cases f1 <;> cases f2 <;> cases f3 <;> cases f4 <;> cases f5 <;> cases q <;> simp [b2n]

theorem t5_ext5 (M : Machine 6) (t : Nat) (hbal : Balanced M)
    (hh : HaltsAt M (bbStart 6 (by decide)) t)
    (hR : (cfgOf M (bbStart 6 (by decide)) t).head = 7)
    (F1 F2 F3 F4 F5 : Nat → Nat → Nat → Bool)
    (hu : ∀ c, Vis (cfgOf M (bbStart 6 (by decide))) t c →
      (F1 c.head c.state.val (tapeNat c.tape) || F2 c.head c.state.val (tapeNat c.tape) ||
       F3 c.head c.state.val (tapeNat c.tape) || F4 c.head c.state.val (tapeNat c.tape) ||
       F5 c.head c.state.val (tapeNat c.tape)) = false)
    (hd : ∀ hv s x, b2n (F1 hv s x) + b2n (F2 hv s x) + b2n (F3 hv s x) + b2n (F4 hv s x) +
      b2n (F5 hv s x) ≤ 1) :
    t + pr (sigR M) (cfgOf M (bbStart 6 (by decide)) t).state.val * 64 + 64 * sumTo (Wq M) 6 +
      (Gn6 M (cfgOf M (bbStart 6 (by decide)) t).state.val F1 + Gn6 M (cfgOf M (bbStart 6 (by decide)) t).state.val F2 +
       Gn6 M (cfgOf M (bbStart 6 (by decide)) t).state.val F3 + Gn6 M (cfgOf M (bbStart 6 (by decide)) t).state.val F4 +
       Gn6 M (cfgOf M (bbStart 6 (by decide)) t).state.val F5) ≤ 2689 := by
  generalize hX : (cfgOf M (bbStart 6 (by decide)) t).state.val = X
  let E : Nat → Nat → Nat → Bool := fun hv s x => F1 hv s x || F2 hv s x || F3 hv s x || F4 hv s x || F5 hv s x
  have hT := t5_ext 6 (by decide) (by decide) M t hbal hh hR E hu
  rw [hX] at hT
  have hpt : ∀ hv s, cnt (fun x => E hv s x && QbR M 6 X hv s x) (2 ^ 6) =
      cnt (fun x => F1 hv s x && QbR M 6 X hv s x) (2 ^ 6) + cnt (fun x => F2 hv s x && QbR M 6 X hv s x) (2 ^ 6) +
      cnt (fun x => F3 hv s x && QbR M 6 X hv s x) (2 ^ 6) + cnt (fun x => F4 hv s x && QbR M 6 X hv s x) (2 ^ 6) +
      cnt (fun x => F5 hv s x && QbR M 6 X hv s x) (2 ^ 6) := by
    intro hv s
    simp only [← sumTo_b2n, ← sumTo_add]
    apply sumTo_ext; intro x _
    exact b2n_or5' _ _ _ _ _ _ (hd hv s x)
  have hG : sumTo (fun hv => sumTo (fun s => cnt (fun x => E hv s x && QbR M 6 X hv s x) (2 ^ 6)) 6) (6 + 2) =
      Gn6 M X F1 + Gn6 M X F2 + Gn6 M X F3 + Gn6 M X F4 + Gn6 M X F5 := by
    simp only [Gn6, hpt, sumTo_add]
  rw [hG] at hT
  simp only [show (2 : Nat) ^ 6 = 64 by rfl, show (6 : Nat) - 2 = 4 by rfl,
    show (2 : Nat) ^ 4 = 16 by rfl] at hT
  omega

theorem get_of_bit (l : List (Fin 2)) (j v : Nat) (hj : j < l.length) (hv : bit (tapeNat l) j = v) :
    ∃ b : Fin 2, l[j]? = some b ∧ b.val = v := by
  obtain ⟨b, hb⟩ := exists_get l j hj
  exact ⟨b, hb, by rw [← hv, tapeNat_bit l j b hb]⟩

/-- Depth 2 of the right-marker sink tree: two right moves into the halting state. -/
theorem unvis_d2R {n : Nat} {M : Machine n} {cfg : Nat → Config n} {t : Nat} (hr : RunL M cfg t n)
    (hR : (cfg t).head = n + 1) (c : Config n) (hcl : c.tape.length = n) (hch : c.head + 1 = n)
    (h1 : 1 ≤ c.head) (b : Fin 2) (hb : c.tape[c.head - 1]? = some b) (s2 : Fin n) (w : Fin 2)
    (hδ1 : M.δ c.state (.work b) = some (s2, .work w, .R)) (b' : Fin 2) (hb' : c.tape[c.head]? = some b')
    (w' : Fin 2) (hδ2 : M.δ s2 (.work b') = some ((cfg t).state, .work w', .R)) :
    Vis cfg t c → c = cfg (t - 2) := by
  intro hv
  have s1 := step_of_R M c b s2 w (by omega) (by omega) hb hδ1
  let y : Config n := ⟨s2, c.head + 1, c.tape.set (c.head - 1) w⟩
  have hyb : y.tape[y.head - 1]? = some b' := by
    show (c.tape.set (c.head - 1) w)[c.head + 1 - 1]? = some b'
    rw [show c.head + 1 - 1 = c.head by omega, List.getElem?_set_ne (by omega)]; exact hb'
  have s2' := step_of_R M y b' (cfg t).state w' (by simp [y]) (by simp [y]; omega) hyb hδ2
  let z : Config n := ⟨(cfg t).state, y.head + 1, y.tape.set (y.head - 1) w'⟩
  have hz : step M z = none := marker_halt M (cfg t) z hr.halt rfl (by simp [z, y]; omega)
    (by simp [z, y, hcl, hr.len t (Nat.le_refl t)]) (Or.inr (by rw [hr.len t (Nat.le_refl t)]; exact hR))
  have hrun : run M 2 c = some z := by
    simp only [run, s1, Option.bind_some]
    show (step M y).bind (run M 0) = some z
    rw [s2']; rfl
  obtain ⟨_, i, hi, hci, hit⟩ := vis_into_halt hr c z 2 hv hrun hz
  rw [← hci, show t - 2 = i by omega]

/-- Removing at most one tape from a count. -/
theorem cnt_minus1 (A : Nat → Bool) (k m : Nat) :
    cnt A m ≤ cnt (fun x => A x && !decide (x = k)) m + 1 := by
  have h := cnt_split_and A (fun x => decide (x = k)) m
  have h2 : cnt (fun x => decide (x = k) && A x) m ≤ cnt (fun x => decide (x = k)) m :=
    cnt_mono_pred _ _ (fun x hx => by simp at hx; simp [hx.1]) m
  have h3 := cnt_single k m
  split at h3 <;> omega

/-- Per entry at n = 6, exact cell counts (no assumption on the target). -/
theorem fent_total6R (M : Machine 6) (p : Fin 6) (b : Fin 2) (q' : Fin 6) (w : Fin 2)
    (hδ : M.δ p (.work b) = some (q', .work w, .R)) :
    3 * ((2 - pr (sigR M) p.val) * (2 - pr (sigL M) p.val) * (2 - pr (sigL M) q'.val) * 4) ≤
      sumTo (fun hv => sumTo (fun s => cnt (FentE M p b hv s) (2 ^ 6)) 6) 8 := by
  rw [sumTo8]
  have hterm : ∀ hv, cnt (FentE M p b hv q'.val) (2 ^ 6) ≤ sumTo (fun s => cnt (FentE M p b hv s) (2 ^ 6)) 6 :=
    fun hv => sumTo_term (fun s => cnt (FentE M p b hv s) (2 ^ 6)) q'.val 6 q'.isLt
  have hc : ∀ hv, 3 ≤ hv → hv + 1 ≤ 6 → cnt (FentE M p b hv q'.val) (2 ^ 6) =
      (2 - pr (sigR M) p.val) * (2 - pr (sigL M) p.val) * (2 - pr (sigL M) q'.val) * 4 := by
    intro hv h3 h6
    rw [cnt_ext _ _ _ (fun x _ => fentE_R M p b q' w hδ hv q'.val x),
      fentR_cnt M 6 p.val q'.val w.val hv w.isLt h3 h6]
  have := hc 3 (by omega) (by omega); have := hc 4 (by omega) (by omega); have := hc 5 (by omega) (by omega)
  have := hterm 3; have := hterm 4; have := hterm 5
  omega

theorem fent_total6L (M : Machine 6) (p : Fin 6) (b : Fin 2) (q' : Fin 6) (w : Fin 2)
    (hδ : M.δ p (.work b) = some (q', .work w, .L)) :
    3 * ((2 - pr (sigR M) q'.val) * (2 - pr (sigR M) p.val) * (2 - pr (sigL M) p.val) * 4) ≤
      sumTo (fun hv => sumTo (fun s => cnt (FentE M p b hv s) (2 ^ 6)) 6) 8 := by
  rw [sumTo8]
  have hterm : ∀ hv, cnt (FentE M p b hv q'.val) (2 ^ 6) ≤ sumTo (fun s => cnt (FentE M p b hv s) (2 ^ 6)) 6 :=
    fun hv => sumTo_term (fun s => cnt (FentE M p b hv s) (2 ^ 6)) q'.val 6 q'.isLt
  have hc : ∀ hv, 2 ≤ hv → hv + 2 ≤ 6 → cnt (FentE M p b hv q'.val) (2 ^ 6) =
      (2 - pr (sigR M) q'.val) * (2 - pr (sigR M) p.val) * (2 - pr (sigL M) p.val) * 4 := by
    intro hv h2 h6
    rw [cnt_ext _ _ _ (fun x _ => fentE_L M p b q' w hδ hv q'.val x),
      fentL_cnt M 6 p.val q'.val w.val hv w.isLt h2 h6]
  have := hc 2 (by omega) (by omega); have := hc 3 (by omega) (by omega); have := hc 4 (by omega) (by omega)
  have := hterm 2; have := hterm 3; have := hterm 4
  omega

/-- The F1 gain of an entry equals its plain count (F1 lies inside the T5 predicate). -/
theorem gn6_fent (M : Machine 6) (X : Nat) (p : Fin 6) (b : Fin 2) :
    Gn6 M X (FentE M p b) = sumTo (fun hv => sumTo (fun s => cnt (FentE M p b hv s) (2 ^ 6)) 6) 8 := by
  unfold Gn6
  apply sumTo_ext; intro hv _; apply sumTo_ext; intro s _; apply cnt_ext; intro x _
  cases h : FentE M p b hv s x
  · rfl
  · simp [(fent_Q M p b X hv s x h).2]

/-- F2 gain ≥ 2·2^(n-2) when every `a_s = 1` state has no entry moving right into `X`. -/
theorem f2_gain2 {n : Nat} (M : Machine n) (hbal : Balanced M) (hn : 2 ≤ n) (X : Nat) (hX : X < n)
    (haX : pr (sigR M) X = 1) (hno : ∀ s, s < n → pr (sigR M) s = 1 → pr (intoR M X) s = 0) :
    2 * 2 ^ (n - 2) ≤ sumTo (fun s => cnt (fun x => F2R M X s x && !intoR M X (2 * s + bit x (n - 1))) (2 ^ n)) n := by
  obtain ⟨s, hs, ha, hf⟩ := exists_unfed M hbal X hX (by omega)
  have hi := into_le1 M hbal X haX s hs
  have := sumTo_term (fun s => cnt (fun x => F2R M X s x && !intoR M X (2 * s + bit x (n - 1))) (2 ^ n)) s n hs
  rw [f2_cnt M X s hn, hf] at this
  have h2 : 2 ≤ (2 - pr (sigR M) s) * (2 - pr (intoR M X) s) := by
    rcases (by omega : pr (sigR M) s = 0 ∨ pr (sigR M) s = 1) with e | e
    · rw [e]; rcases (by omega : pr (intoR M X) s = 0 ∨ pr (intoR M X) s = 1) with e' | e' <;> rw [e'] <;> decide
    · rw [e, hno s hs e]; decide
  have h4 := Nat.mul_le_mul_right (2 ^ (n - 2)) h2
  simp only [b2n, Bool.not_false, ite_true, Nat.one_mul] at this
  omega

end Stab
