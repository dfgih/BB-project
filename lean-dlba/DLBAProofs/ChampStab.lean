import DLBAParity.Lemmas
import DLBAProofs.InteriorHaltsShorter

/-!
# BB_DLBA upper bounds T2, T5 on a tape of `L` cells (namespace `ChampStab`)

Builds on `DP017` (`DLBAProofs.InteriorHaltsShorter`). Main results: `ChampStab.t1_gen`, `ChampStab.t2`,
`ChampStab.t5_gen`, `ChampStab.t5_even`.
-/
namespace ChampStab
open DLBAParity DP017

/-! ## Signatures (table level) -/

/-- The work entry with index `e = 2 s + b`: if it writes a work symbol `w` and moves
right into state `q'`, its signature index `2 q' + w`. -/
def rawR {q : Nat} : Option (Fin q × Cell × Dir) → Option Nat
  | some (q', .work w, .R) => some (2 * q'.val + w.val)
  | _ => none

def resR {q : Nat} (M : Machine q) (e : Nat) : Option Nat :=
  if h : e / 2 < q then rawR (M.δ ⟨e / 2, h⟩ (.work ⟨e % 2, Nat.mod_lt _ (by decide)⟩))
  else none

/-- Same for left-moving work entries. -/
def rawL {q : Nat} : Option (Fin q × Cell × Dir) → Option Nat
  | some (q', .work w, .L) => some (2 * q'.val + w.val)
  | _ => none

def resL {q : Nat} (M : Machine q) (e : Nat) : Option Nat :=
  if h : e / 2 < q then rawL (M.δ ⟨e / 2, h⟩ (.work ⟨e % 2, Nat.mod_lt _ (by decide)⟩))
  else none

/-- `(q', w, R)` (index `2 q' + w`) is the signature of some work entry. -/
def sigR {q : Nat} (M : Machine q) (k : Nat) : Bool := by
  classical exact decide (∃ e, e < 2 * q ∧ resR M e = some k)

def sigL {q : Nat} (M : Machine q) (k : Nat) : Bool := by
  classical exact decide (∃ e, e < 2 * q ∧ resL M e = some k)

/-- Numbers of distinct right / left signatures (`A`, `B` of the paper). -/
def nR {q : Nat} (M : Machine q) : Nat := cnt (sigR M) (2 * q)
def nL {q : Nat} (M : Machine q) : Nat := cnt (sigL M) (2 * q)

/-- Balanced: `A = B = n`. -/
def Balanced {n : Nat} (M : Machine n) : Prop := nR M = n ∧ nL M = n

theorem idx_div {q : Nat} (s : Fin q) (b : Fin 2) : (2 * s.val + b.val) / 2 = s.val := by
  have := b.isLt; omega
theorem idx_mod {q : Nat} (s : Fin q) (b : Fin 2) : (2 * s.val + b.val) % 2 = b.val := by
  have := b.isLt; omega

theorem resR_of {q : Nat} (M : Machine q) (s : Fin q) (b : Fin 2) (q' : Fin q) (w : Fin 2)
    (hδ : M.δ s (.work b) = some (q', .work w, .R)) :
    resR M (2 * s.val + b.val) = some (2 * q'.val + w.val) := by
  unfold resR
  have h1 : (2 * s.val + b.val) / 2 < q := by rw [idx_div]; exact s.isLt
  rw [dif_pos h1]
  have e : M.δ ⟨(2 * s.val + b.val) / 2, h1⟩ (.work ⟨(2 * s.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩)
      = some (q', .work w, .R) := by
    rw [← hδ]; congr 1
    · exact Fin.ext (idx_div s b)
    · congr 1; exact Fin.ext (idx_mod s b)
  rw [e]; rfl

theorem resL_of {q : Nat} (M : Machine q) (s : Fin q) (b : Fin 2) (q' : Fin q) (w : Fin 2)
    (hδ : M.δ s (.work b) = some (q', .work w, .L)) :
    resL M (2 * s.val + b.val) = some (2 * q'.val + w.val) := by
  unfold resL
  have h1 : (2 * s.val + b.val) / 2 < q := by rw [idx_div]; exact s.isLt
  rw [dif_pos h1]
  have e : M.δ ⟨(2 * s.val + b.val) / 2, h1⟩ (.work ⟨(2 * s.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩)
      = some (q', .work w, .L) := by
    rw [← hδ]; congr 1
    · exact Fin.ext (idx_div s b)
    · congr 1; exact Fin.ext (idx_mod s b)
  rw [e]; rfl

theorem sigR_of {q : Nat} (M : Machine q) (s : Fin q) (b : Fin 2) (q' : Fin q) (w : Fin 2)
    (hδ : M.δ s (.work b) = some (q', .work w, .R)) : sigR M (2 * q'.val + w.val) = true := by
  simp only [sigR, decide_eq_true_eq]
  exact ⟨2 * s.val + b.val, by have := s.isLt; have := b.isLt; omega, resR_of M s b q' w hδ⟩

theorem sigL_of {q : Nat} (M : Machine q) (s : Fin q) (b : Fin 2) (q' : Fin q) (w : Fin 2)
    (hδ : M.δ s (.work b) = some (q', .work w, .L)) : sigL M (2 * q'.val + w.val) = true := by
  simp only [sigL, decide_eq_true_eq]
  exact ⟨2 * s.val + b.val, by have := s.isLt; have := b.isLt; omega, resL_of M s b q' w hδ⟩

theorem resR_resL {q : Nat} (M : Machine q) (e : Nat) :
    ¬ ((resR M e).isSome = true ∧ (resL M e).isSome = true) := by
  unfold resR resL
  split
  · rename_i h
    generalize M.δ _ _ = o
    rcases o with _ | ⟨q', c, d⟩
    · simp [rawR]
    · cases c <;> cases d <;> simp [rawR, rawL]
  · simp

/-- Counting through a partial map with images in `[0, M)`. -/
theorem cnt_image (f : Nat → Bool) (r : Nat → Option Nat) (N M : Nat)
    (hf : ∀ k, k < N → f k = true → ∃ e, e < M ∧ r e = some k) :
    cnt f N ≤ cnt (fun e => (r e).isSome) M := by
  classical
  let fr : Nat → Bool := fun e => (r e).isSome
  let g : Nat → Nat := fun k =>
    if h : ∃ e, e < M ∧ r e = some k then cnt fr (Classical.choose h) else 0
  have hg : ∀ k, k < N → f k = true → ∃ e, e < M ∧ r e = some k ∧ g k = cnt fr e := by
    intro k hk hfk
    have h := hf k hk hfk
    refine ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2, ?_⟩
    simp only [g, dif_pos h]
  apply cnt_pigeon f g N
  · intro k hk hfk
    obtain ⟨e, he, hr, hge⟩ := hg k hk hfk
    rw [hge]; exact cnt_lt_of fr e M he (by simp [fr, hr])
  · intro k k' hk hk' hfk hfk' he
    obtain ⟨e, _, hr, hge⟩ := hg k hk hfk
    obtain ⟨e', _, hr', hge'⟩ := hg k' hk' hfk'
    have hee : e = e' := by
      rw [hge, hge'] at he
      rcases Nat.lt_trichotomy e e' with h | h | h
      · have := cnt_lt_of fr e e' h (by simp [fr, hr]); omega
      · exact h
      · have := cnt_lt_of fr e' e h (by simp [fr, hr']); omega
    subst hee
    rw [hr] at hr'
    exact Option.some.inj hr'

theorem nR_nL_le {q : Nat} (M : Machine q) : nR M + nL M ≤ 2 * q := by
  have h1 : nR M ≤ cnt (fun e => (resR M e).isSome) (2 * q) :=
    cnt_image _ _ _ _ (fun k _ hk => by simpa [sigR] using hk)
  have h2 : nL M ≤ cnt (fun e => (resL M e).isSome) (2 * q) :=
    cnt_image _ _ _ _ (fun k _ hk => by simpa [sigL] using hk)
  have h3 := cnt_or _ _ (resR_resL M) (2 * q)
  have h4 := cnt_le (fun e => (resR M e).isSome || (resL M e).isSome) (2 * q)
  omega

/-! ## Post-step crossing facts -/

theorem step_R_post {q : Nat} (M : Machine q) (c d : Config q) (b : Fin 2) (hp : c.head ≠ 0)
    (hb : c.tape[c.head - 1]? = some b) (hs : step M c = some d) (hd : d.head = c.head + 1) :
    ∃ w : Fin 2, d.tape[c.head - 1]? = some w ∧ sigR M (2 * d.state.val + w.val) = true := by
  unfold step at hs
  rw [read_work c b hp hb] at hs
  rcases hδ : M.δ c.state (.work b) with _ | ⟨q', s, dir⟩
  · simp [hδ] at hs
  · rw [hδ] at hs
    cases s with
    | lend => simp at hs
    | rend => simp at hs
    | work w =>
      cases dir with
      | L => simp [hp] at hs; subst hs; simp at hd
      | R =>
        simp at hs
        obtain ⟨_, hs⟩ := hs
        subst hs
        refine ⟨w, ?_, sigR_of M c.state b q' w hδ⟩
        have hlt : c.head - 1 < c.tape.length := by
          rcases Nat.lt_or_ge (c.head - 1) c.tape.length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at hb; simp at hb
        show (c.tape.set (c.head - 1) w)[c.head - 1]? = some w
        simp [hlt]

theorem step_L_post {q : Nat} (M : Machine q) (c d : Config q) (b : Fin 2) (hp : c.head ≠ 0)
    (hb : c.tape[c.head - 1]? = some b) (hs : step M c = some d) (hd : d.head + 1 = c.head) :
    ∃ w : Fin 2, d.tape[c.head - 1]? = some w ∧ sigL M (2 * d.state.val + w.val) = true := by
  unfold step at hs
  rw [read_work c b hp hb] at hs
  rcases hδ : M.δ c.state (.work b) with _ | ⟨q', s, dir⟩
  · simp [hδ] at hs
  · rw [hδ] at hs
    cases s with
    | lend => simp at hs
    | rend => simp at hs
    | work w =>
      cases dir with
      | R => simp at hs; obtain ⟨_, hs⟩ := hs; subst hs; simp at hd; omega
      | L =>
        simp [hp] at hs
        subst hs
        refine ⟨w, ?_, sigL_of M c.state b q' w hδ⟩
        have hlt : c.head - 1 < c.tape.length := by
          rcases Nat.lt_or_ge (c.head - 1) c.tape.length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at hb; simp at hb
        show (c.tape.set (c.head - 1) w)[c.head - 1]? = some w
        simp [hlt]

end ChampStab
namespace ChampStab
open DLBAParity DP017

/-- `count_bound` with the head at any fixed cell `hp` and the counted cell `p`. -/
theorem count_bound2 {q : Nat} (cfg : Nat → Config q) (t L p hp : Nat)
    (E : Fin q → Fin 2 → Bool) (Ek : Nat → Bool)
    (hEk : ∀ (s : Fin q) (b : Fin 2), Ek (2 * s.val + b.val) = E s b)
    (hlen : ∀ i, i < t → (cfg i).tape.length = L)
    (hinj : ∀ i j, i < j → j < t → cfg i ≠ cfg j)
    (hp1 : 1 ≤ p) (hpL : p ≤ L) (S : Nat → Bool)
    (hS : ∀ i, i < t → S i = true → (cfg i).head = hp ∧
      ∃ b, (cfg i).tape[p - 1]? = some b ∧ E (cfg i).state b = true) :
    cnt S t ≤ cnt Ek (2 * q) * 2 ^ (L - 1) := by
  let bOf : Nat → Fin 2 := fun i => ((cfg i).tape[p - 1]?).getD 0
  let kOf : Nat → Nat := fun i => 2 * (cfg i).state.val + (bOf i).val
  let g : Nat → Nat := fun i =>
    cnt Ek (kOf i) * 2 ^ (L - 1) + tapeNat ((cfg i).tape.eraseIdx (p - 1))
  have hb : ∀ i, i < t → S i = true → (cfg i).head = hp ∧
      (cfg i).tape[p - 1]? = some (bOf i) ∧ Ek (kOf i) = true := by
    intro i hi hs
    obtain ⟨hh, b, hb, he⟩ := hS i hi hs
    refine ⟨hh, ?_, ?_⟩
    · simp only [bOf, hb, Option.getD_some]
    · have : bOf i = b := by simp only [bOf, hb, Option.getD_some]
      simp only [kOf, hEk, this, he]
  have hkq : ∀ i, kOf i < 2 * q := by
    intro i
    have := (cfg i).state.isLt
    have := (bOf i).isLt
    simp only [kOf]; omega
  have htn : ∀ i, i < t → tapeNat ((cfg i).tape.eraseIdx (p - 1)) < 2 ^ (L - 1) := by
    intro i hi
    have := tapeNat_lt ((cfg i).tape.eraseIdx (p - 1))
    rw [List.length_eraseIdx, hlen i hi] at this
    simp only [show p - 1 < L by omega, ite_true] at this
    exact this
  apply cnt_pigeon S g t
  · intro i hi hs
    obtain ⟨_, _, he⟩ := hb i hi hs
    exact mul_add_lt (cnt_lt_of Ek _ _ (hkq i) he) (htn i hi)
  · intro i j hi hj hsi hsj hg
    obtain ⟨hhi, hbi, hei⟩ := hb i hi hsi
    obtain ⟨hhj, hbj, hej⟩ := hb j hj hsj
    obtain ⟨hr, ht⟩ := mul_add_inj (htn i hi) (htn j hj) hg
    have hk : kOf i = kOf j := by
      rcases Nat.lt_trichotomy (kOf i) (kOf j) with h | h | h
      · have := cnt_lt_of Ek _ _ h hei; omega
      · exact h
      · have := cnt_lt_of Ek _ _ h hej; omega
    have hbv : (bOf i).val = (bOf j).val := by
      have := (bOf i).isLt; have := (bOf j).isLt; simp only [kOf] at hk; omega
    have hsv : (cfg i).state.val = (cfg j).state.val := by
      have := (bOf i).isLt; have := (bOf j).isLt; simp only [kOf] at hk; omega
    have hbe : bOf i = bOf j := Fin.ext hbv
    have hlen' : ((cfg i).tape.eraseIdx (p - 1)).length = ((cfg j).tape.eraseIdx (p - 1)).length := by
      simp only [List.length_eraseIdx, hlen i hi, hlen j hj]
    have hte := tapeNat_inj _ _ hlen' ht
    have htape : (cfg i).tape = (cfg j).tape :=
      eraseIdx_inj _ _ (p - 1) (by rw [hlen i hi]; omega) (by rw [hlen i hi, hlen j hj])
        (by rw [hbi, hbj, hbe]) hte
    have hc : cfg i = cfg j := by
      have e1 : cfg i = ⟨(cfg i).state, (cfg i).head, (cfg i).tape⟩ := rfl
      have e2 : cfg j = ⟨(cfg j).state, (cfg j).head, (cfg j).tape⟩ := rfl
      rw [e1, e2, Fin.ext hsv, hhi, hhj, htape]
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd hc (hinj i j h hj)
    · exact h
    · exact absurd hc.symm (hinj j i h hi)

/-- Basic facts on a halting run. -/
theorem run_facts {q : Nat} (M : Machine q) (c0 : Config q) (L : Nat)
    (hv0 : c0.tape.length = L ∧ c0.head ≤ L + 1) (t : Nat) (hh : HaltsAt M c0 t) :
    cfgOf M c0 0 = c0 ∧
    (∀ i, i < t → step M (cfgOf M c0 i) = some (cfgOf M c0 (i + 1))) ∧
    step M (cfgOf M c0 t) = none ∧
    (∀ i, i ≤ t → (cfgOf M c0 i).tape.length = L ∧ (cfgOf M c0 i).head ≤ L + 1) ∧
    (∀ i j, i < j → j ≤ t → cfgOf M c0 i ≠ cfgOf M c0 j) := by
  obtain ⟨cf, hrun, hstop⟩ := hh
  let cfg := cfgOf M c0
  have h0 : cfg 0 = c0 := by simp [cfg, cfgOf, run]
  have hpre : ∀ i, i ≤ t → run M i c0 = some (cfg i) := by
    intro i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [run_add] at hrun
    cases h : run M i c0 with
    | none => simp [h] at hrun
    | some c => simp [cfg, cfgOf, h]
  have hcf : cfg t = cf := by
    have := hpre t (Nat.le_refl _); rw [hrun] at this; exact (Option.some.inj this).symm
  have hstep : ∀ i, i < t → step M (cfg i) = some (cfg (i + 1)) := by
    intro i hi
    have h1 := hpre (i + 1) hi
    rw [run_add, hpre i (by omega)] at h1
    simp only [Option.bind_some, run] at h1
    cases hs : step M (cfg i) with
    | none => simp [hs] at h1
    | some d => simp [hs] at h1; rw [h1]
  have hvalid : ∀ i, i ≤ t → (cfg i).tape.length = L ∧ (cfg i).head ≤ L + 1 := by
    intro i
    induction i with
    | zero => intro _; rw [h0]; exact hv0
    | succ i ih =>
      intro hi
      exact step_valid M L _ _ (ih (by omega)) (hstep i (by omega))
  have hnorep : ∀ i j, i < j → j ≤ t → cfg i ≠ cfg j := by
    intro i j hij hjt hc
    obtain ⟨k0, hk0⟩ := Nat.exists_eq_add_of_le hjt
    have h1 : run M (i + k0) c0 = some cf := by
      have e1 : run M (i + k0) c0 = run M k0 (cfg i) := by
        rw [run_add, hpre i (by omega)]; rfl
      have e2 : run M (j + k0) c0 = run M k0 (cfg j) := by
        rw [run_add, hpre j hjt]; rfl
      rw [e1, hc, ← e2, ← hk0]
      exact hrun
    have := haltsAt_unique M c0 t (i + k0) ⟨cf, hrun, hstop⟩ ⟨cf, h1, hstop⟩
    omega
  exact ⟨h0, hstep, by show step M (cfg t) = none; rw [hcf]; exact hstop, hvalid, hnorep⟩

/-- T1 (signature form, without the `[B<A]` refinement): `A`, `B` = numbers of distinct
right / left signatures of the table, `u = 2^(L-1)`. -/
theorem t1_gen {q : Nat} (M : Machine q) (c0 : Config q) (L : Nat)
    (hL : 1 ≤ L) (hlen0 : c0.tape.length = L) (hh0 : c0.head = 1) (t : Nat)
    (hh : HaltsAt M c0 t) :
    t ≤ 2 * nL M * 2 ^ (L - 1) + (L - 1) * (2 * min (nR M) (nL M) * 2 ^ (L - 1) + 1) +
      2 * nR M * 2 ^ (L - 1) := by
  obtain ⟨h0, hstep, _, hvalid, hnorep⟩ :=
    run_facts M c0 L ⟨hlen0, by omega⟩ t hh
  let cfg := cfgOf M c0
  let A := nR M
  let B := nL M
  let u := 2 ^ (L - 1)
  let hd : Nat → Nat := fun i => (cfg i).head
  have hwalk : Walk hd t := fun i hi => step_moves M _ _ (hstep i hi)
  have hd0 : hd 0 = 1 := by show (cfgOf M c0 0).head = 1; rw [h0, hh0]
  let cfg' : Nat → Config q := fun i => cfg (i + 1)
  have hlenT : ∀ i, i < t → (cfg' i).tape.length = L := fun i hi => (hvalid (i + 1) (by omega)).1
  have hlenT0 : ∀ i, i < t → (cfg i).tape.length = L := fun i hi => (hvalid i (by omega)).1
  have hinjT : ∀ i j, i < j → j < t → cfg' i ≠ cfg' j :=
    fun i j hij hj => hnorep (i + 1) (j + 1) (by omega) (by omega)
  -- right crossings from work cell j: post-step config has a right signature at cell j
  have hx : ∀ j, 1 ≤ j → j ≤ L → cnt (rgt hd j) t ≤ A * u := by
    intro j hj1 hjL
    apply count_bound2 cfg' t L j (j + 1) (fun s b => sigR M (2 * s.val + b.val)) (sigR M)
      (fun _ _ => rfl) hlenT hinjT hj1 hjL
    intro i hi hs
    simp only [rgt, hd, decide_eq_true_eq] at hs
    obtain ⟨hs1, hs2⟩ := hs
    refine ⟨hs2, ?_⟩
    obtain ⟨b, hb⟩ := exists_get (cfg i).tape (j - 1) (by rw [hlenT0 i hi]; omega)
    have := step_R_post M (cfg i) (cfg (i + 1)) b (by omega) (by rw [hs1]; exact hb)
      (hstep i hi) (by omega)
    rw [hs1] at this
    exact this
  -- left crossings from work cell j + 1
  have hy : ∀ j, j + 1 ≤ L → cnt (lft hd j) t ≤ B * u := by
    intro j hjL
    apply count_bound2 cfg' t L (j + 1) j (fun s b => sigL M (2 * s.val + b.val)) (sigL M)
      (fun _ _ => rfl) hlenT hinjT (by omega) hjL
    intro i hi hs
    simp only [lft, hd, decide_eq_true_eq] at hs
    obtain ⟨hs1, hs2⟩ := hs
    refine ⟨hs2, ?_⟩
    obtain ⟨b, hb⟩ := exists_get (cfg i).tape (j + 1 - 1) (by rw [hlenT0 i hi]; omega)
    have := step_L_post M (cfg i) (cfg (i + 1)) b (by omega) (by rw [hs1]; exact hb)
      (hstep i hi) (by omega)
    rw [hs1] at this
    exact this
  have htot := total hd L t hwalk (fun i hi => (hvalid i hi).2)
  let e : Nat → Nat := fun j => cnt (rgt hd j) t + cnt (lft hd j) t
  have hsplit := sum_split e L (2 * min A B * u + 1) hL (by
    intro j hj1 hjL
    have halt := alternation hd j t hwalk
    simp only [hd0, show ¬ j < 1 by omega, ite_false] at halt
    have h1 := hx j hj1 (by omega)
    have h2 := hy j (by omega)
    show cnt (rgt hd j) t + cnt (lft hd j) t ≤ 2 * min A B * u + 1
    rcases Nat.le_total A B with hab | hab
    · rw [Nat.min_eq_left hab, Nat.mul_assoc]
      split at halt <;> omega
    · rw [Nat.min_eq_right hab, Nat.mul_assoc]
      split at halt <;> omega)
  have he0 : e 0 ≤ 2 * B * u := by
    have halt := alternation hd 0 t hwalk
    simp only [hd0, show 0 < 1 by omega, ite_true] at halt
    have h2 := hy 0 (by omega)
    show cnt (rgt hd 0) t + cnt (lft hd 0) t ≤ 2 * B * u
    rw [Nat.mul_assoc]
    split at halt <;> omega
  have heL : e L ≤ 2 * A * u := by
    have halt := alternation hd L t hwalk
    simp only [hd0, show ¬ L < 1 by omega, ite_false] at halt
    have h1 := hx L hL (Nat.le_refl _)
    show cnt (rgt hd L) t + cnt (lft hd L) t ≤ 2 * A * u
    rw [Nat.mul_assoc]
    split at halt <;> omega
  have : t = sumTo e (L + 1) := htot.symm
  show t ≤ 2 * B * u + (L - 1) * (2 * min A B * u + 1) + 2 * A * u
  omega

/-- **T2.** A run from the busy beaver start whose table is not balanced (`A = B = n`
fails for the distinct right / left signatures) halts within `(n² + 1) 2ⁿ + n - 1` steps. -/
theorem t2 (n : Nat) (h : 0 < n) (M : Machine n) (t : Nat)
    (hnb : ¬ Balanced M) (hh : HaltsAt M (bbStart n h) t) :
    t ≤ (n * n + 1) * 2 ^ n + n - 1 := by
  have ht := t1_gen M (bbStart n h) n h (by simp [bbStart]) rfl t hh
  have hAB := nR_nL_le M
  have hmin : min (nR M) (nL M) + 1 ≤ n := by
    simp only [Balanced] at hnb
    rcases Nat.le_total (nR M) (nL M) with hab | hab
    · rw [Nat.min_eq_left hab]; omega
    · rw [Nat.min_eq_right hab]; omega
  generalize nR M = A at hAB ht hmin
  generalize nL M = B at hAB ht hmin
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at ht ⊢
  generalize hu : 2 ^ m = u at ht
  have hpow : 2 ^ (m + 1) = 2 * u := by rw [Nat.pow_succ, hu, Nat.mul_comm]
  rw [hpow]
  have k1 : (A + B) * u ≤ (2 * m + 2) * u := Nat.mul_le_mul_right _ (by omega)
  have k2 : m * (2 * min A B * u + 1) ≤ m * (2 * m * u + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (by omega))) _)
  have e1 : 2 * B * u + 2 * A * u = 2 * ((A + B) * u) := by grind
  have e2 : ((m + 1) * (m + 1) + 1) * (2 * u) + m =
      2 * ((2 * m + 2) * u) + m * (2 * m * u + 1) := by grind
  omega

end ChampStab
namespace ChampStab
open DLBAParity DP017

/-! ## Counting toolkit -/

def b2n (b : Bool) : Nat := if b then 1 else 0

theorem b2n_le (b : Bool) : b2n b ≤ 1 := by cases b <;> simp [b2n]

theorem cnt_ext (f g : Nat → Bool) : ∀ m, (∀ k, k < m → f k = g k) → cnt f m = cnt g m := by
  intro m; induction m with
  | zero => intro _; rfl
  | succ m ih => intro h; simp only [cnt]; rw [ih (fun k hk => h k (by omega)), h m (by omega)]

theorem cnt_const (c : Bool) : ∀ m, cnt (fun _ => c) m = b2n c * m := by
  intro m; induction m with
  | zero => simp [cnt]
  | succ m ih => cases c <;> simp_all [cnt, b2n] <;> omega

theorem cnt_add (f : Nat → Bool) (a : Nat) : ∀ b, cnt f (a + b) = cnt f a + cnt (fun k => f (a + k)) b := by
  intro b; induction b with
  | zero => simp [cnt]
  | succ b ih =>
    show cnt f (a + b + 1) = _
    simp only [cnt, ih]; omega

theorem cnt_low (f : Nat → Bool) : ∀ K, cnt f (2 * K) = cnt (fun x => f (2 * x)) K + cnt (fun x => f (2 * x + 1)) K := by
  intro K; induction K with
  | zero => simp [cnt]
  | succ K ih =>
    show cnt f (2 * K + 1 + 1) = _
    simp only [cnt, ih]; omega

theorem cnt_pair (f : Nat → Bool) : ∀ m, cnt f (2 * m) = sumTo (fun s => b2n (f (2 * s)) + b2n (f (2 * s + 1))) m := by
  intro m; induction m with
  | zero => simp [cnt, sumTo]
  | succ m ih =>
    show cnt f (2 * m + 1 + 1) = _
    simp only [cnt, sumTo, ih, b2n]; omega

theorem cnt_all (f : Nat → Bool) (m : Nat) (h : m ≤ cnt f m) : ∀ k, k < m → f k = true := by
  intro k hk
  cases hf : f k
  · have := cnt_le_pred f k m hk hf; omega
  · rfl

theorem div_mod_of {P s x : Nat} (hx : x < P) : (s * P + x) / P = s ∧ (s * P + x) % P = x := by
  have h1 := Nat.div_add_mod (s * P + x) P
  have h2 : (s * P + x) % P < P := Nat.mod_lt _ (by omega)
  have := mul_add_inj (P := P) (A := (s * P + x) / P) (A' := s) h2 hx (by rw [Nat.mul_comm]; omega)
  exact this

theorem cnt_mul_div (Q : Nat → Nat → Bool) (P : Nat) : ∀ m,
    cnt (fun k => Q (k / P) (k % P)) (m * P) = sumTo (fun s => cnt (Q s) P) m := by
  intro m; induction m with
  | zero => simp [cnt, sumTo]
  | succ m ih =>
    rw [Nat.succ_mul, cnt_add, ih]
    simp only [sumTo]
    congr 1
    apply cnt_ext
    intro x hx
    obtain ⟨e1, e2⟩ := div_mod_of (s := m) hx
    simp only [e1, e2]

theorem sumTo_le (f g : Nat → Nat) : ∀ m, (∀ s, s < m → f s ≤ g s) → sumTo f m ≤ sumTo g m := by
  intro m; induction m with
  | zero => intro _; simp [sumTo]
  | succ m ih => intro h; simp only [sumTo]; have := ih (fun s hs => h s (by omega)); have := h m (by omega); omega

theorem sumTo_le_minus (f g : Nat → Nat) (X c : Nat) : ∀ m, (∀ s, s < m → f s ≤ g s) → X < m →
    f X + c ≤ g X → sumTo f m + c ≤ sumTo g m := by
  intro m; induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro h hX hc
    simp only [sumTo]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hX) with e | e
    · subst e; have := sumTo_le f g X (fun s hs => h s (by omega)); omega
    · have := ih (fun s hs => h s (by omega)) e hc; have := h m (by omega); omega

theorem sumTo_mul_right (f : Nat → Nat) (c : Nat) : ∀ m, sumTo (fun s => f s * c) m = sumTo f m * c := by
  intro m; induction m with
  | zero => simp [sumTo]
  | succ m ih => simp only [sumTo, ih, Nat.add_mul]

theorem sumTo_const (c : Nat) : ∀ m, sumTo (fun _ => c) m = m * c := by
  intro m; induction m with
  | zero => simp [sumTo]
  | succ m ih => simp only [sumTo, ih, Nat.succ_mul]

theorem sumTo_term (f : Nat → Nat) (X : Nat) : ∀ m, X < m → f X ≤ sumTo f m := by
  intro m; induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro h; simp only [sumTo]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | e
    · subst e; omega
    · have := ih e; omega

/-- Times split by head position. -/
theorem cnt_heads (hd : Nat → Nat) (K : Nat) : ∀ T, (∀ i, i < T → hd i < K) →
    sumTo (fun h => cnt (fun i => decide (hd i = h)) T) K = T := by
  intro T; induction T with
  | zero =>
    intro _
    have z : ∀ m, sumTo (fun h => cnt (fun i => decide (hd i = h)) 0) m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp only [sumTo, ih]; rfl
    exact z _
  | succ T ih =>
    intro hb
    have e : ∀ j, j < K → cnt (fun i => decide (hd i = j)) (T + 1) =
        cnt (fun i => decide (hd i = j)) T + (if j = hd T then 1 else 0) := by
      intro j _
      simp only [cnt]
      by_cases hj : j = hd T
      · subst hj; simp
      · have : ¬ hd T = j := fun h => hj h.symm
        simp [hj, this]
    rw [sumTo_ext _ _ _ e, sumTo_add, ih (fun i hi => hb i (by omega)), sumTo_ind]
    simp [hb T (by omega)]

/-- Splitting the head sum: cells 0, 1, the middle cells `2 … n-1`, cells `n`, `n+1`. -/
theorem sum_split2 (e : Nat → Nat) (n K : Nat) (hn : 2 ≤ n)
    (hin : ∀ j, 2 ≤ j → j < n → e j ≤ K) :
    sumTo e (n + 2) ≤ e 0 + e 1 + (n - 2) * K + e n + e (n + 1) := by
  have key : ∀ d, d + 2 ≤ n → sumTo e (d + 2) ≤ e 0 + e 1 + d * K := by
    intro d; induction d with
    | zero => intro _; simp [sumTo]
    | succ d ih =>
      intro hd
      have := ih (by omega)
      have := hin (d + 2) (by omega) (by omega)
      show sumTo e (d + 2) + e (d + 2) ≤ _
      rw [Nat.succ_mul]; omega
  have := key (n - 2) (by omega)
  rw [show n - 2 + 2 = n by omega] at this
  show sumTo e n + e n + e (n + 1) ≤ _
  omega

/-! ## Bits of a tape number -/

def bit (x j : Nat) : Nat := x / 2 ^ j % 2

theorem bit_lt (x j : Nat) : bit x j < 2 := Nat.mod_lt _ (by decide)

@[simp] theorem bit_e0 (x : Nat) : bit (2 * x) 0 = 0 := by simp [bit]
@[simp] theorem bit_o0 (x : Nat) : bit (2 * x + 1) 0 = 1 := by simp [bit]

theorem bit_succ (x c j : Nat) (hc : c < 2) : bit (2 * x + c) (j + 1) = bit x j := by
  unfold bit
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.div_div_eq_div_mul]
  have : (2 * x + c) / 2 = x := by omega
  rw [this]

@[simp] theorem bit_es (x j : Nat) : bit (2 * x) (j + 1) = bit x j := by
  have := bit_succ x 0 j (by decide); simpa using this
@[simp] theorem bit_os (x j : Nat) : bit (2 * x + 1) (j + 1) = bit x j := bit_succ x 1 j (by decide)

theorem cnt_bit1 (F : Nat → Bool) : ∀ n j, j < n →
    cnt (fun x => F (bit x j)) (2 ^ n) = (b2n (F 0) + b2n (F 1)) * 2 ^ (n - 1) := by
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    rw [Nat.pow_succ, Nat.mul_comm, cnt_low]
    cases j with
    | zero =>
      simp only [bit_e0, bit_o0, cnt_const, Nat.add_sub_cancel]
      rw [Nat.add_mul]
    | succ j =>
      simp only [bit_es, bit_os]
      rw [ih j (by omega)]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.pow_succ]
      grind

theorem cnt_bit2 (G : Nat → Nat → Bool) : ∀ n j k, j < k → k < n →
    cnt (fun x => G (bit x j) (bit x k)) (2 ^ n) =
      (b2n (G 0 0) + b2n (G 0 1) + b2n (G 1 0) + b2n (G 1 1)) * 2 ^ (n - 2) := by
  intro n
  induction n with
  | zero => intro j k _ hk; omega
  | succ n ih =>
    intro j k hjk hk
    rw [Nat.pow_succ, Nat.mul_comm, cnt_low]
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    cases j with
    | zero =>
      simp only [bit_e0, bit_o0, bit_es, bit_os]
      rw [cnt_bit1 (G 0) n k (by omega), cnt_bit1 (G 1) n k (by omega)]
      simp only [show n + 1 - 2 = n - 1 by omega]
      grind
    | succ j =>
      simp only [bit_es, bit_os]
      rw [ih j k (by omega) (by omega)]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      simp only [show m + 2 + 1 - 2 = m + 1 by omega, Nat.add_sub_cancel, Nat.pow_succ]
      grind

theorem tapeNat_bit : ∀ (l : List (Fin 2)) (j : Nat) (b : Fin 2), l[j]? = some b →
    bit (tapeNat l) j = b.val := by
  intro l
  induction l with
  | nil => intro j b h; simp at h
  | cons a l ih =>
    intro j b h
    simp only [tapeNat]
    cases j with
    | zero =>
      simp at h; subst h
      simp [bit]
    | succ j =>
      simp at h
      rw [Nat.add_comm, bit_succ _ _ _ a.isLt]
      exact ih j b h

end ChampStab
namespace ChampStab
open DLBAParity DP017

/-! ## Machine facts for T5 -/

theorem resR_eq {q : Nat} (M : Machine q) (s : Fin q) (b : Fin 2) :
    resR M (2 * s.val + b.val) = rawR (M.δ s (.work b)) := by
  unfold resR
  have h1 : (2 * s.val + b.val) / 2 < q := by rw [idx_div]; exact s.isLt
  rw [dif_pos h1]
  have e : M.δ ⟨(2 * s.val + b.val) / 2, h1⟩ (.work ⟨(2 * s.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩)
      = M.δ s (.work b) := by
    congr 1
    · exact Fin.ext (idx_div s b)
    · congr 1; exact Fin.ext (idx_mod s b)
  rw [e]

theorem resL_eq {q : Nat} (M : Machine q) (s : Fin q) (b : Fin 2) :
    resL M (2 * s.val + b.val) = rawL (M.δ s (.work b)) := by
  unfold resL
  have h1 : (2 * s.val + b.val) / 2 < q := by rw [idx_div]; exact s.isLt
  rw [dif_pos h1]
  have e : M.δ ⟨(2 * s.val + b.val) / 2, h1⟩ (.work ⟨(2 * s.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩)
      = M.δ s (.work b) := by
    congr 1
    · exact Fin.ext (idx_div s b)
    · congr 1; exact Fin.ext (idx_mod s b)
  rw [e]

theorem rawR_some {q : Nat} (o : Option (Fin q × Cell × Dir)) (r : Nat) (h : rawR o = some r) :
    ∃ q' w, o = some (q', .work w, .R) ∧ r = 2 * q'.val + w.val := by
  rcases o with _ | ⟨q', c, d⟩
  · simp [rawR] at h
  · cases c <;> cases d <;> simp [rawR] at h
    exact ⟨q', _, rfl, h.symm⟩

theorem rawL_some {q : Nat} (o : Option (Fin q × Cell × Dir)) (r : Nat) (h : rawL o = some r) :
    ∃ q' w, o = some (q', .work w, .L) ∧ r = 2 * q'.val + w.val := by
  rcases o with _ | ⟨q', c, d⟩
  · simp [rawL] at h
  · cases c <;> cases d <;> simp [rawL] at h
    exact ⟨q', _, rfl, h.symm⟩

theorem isRe_of {q : Nat} (M : Machine q) (s : Fin q) (b : Fin 2)
    (h : (resR M (2 * s.val + b.val)).isSome = true) : isRe M s b = true := by
  rw [resR_eq] at h
  rcases hr : rawR (M.δ s (.work b)) with _ | r
  · rw [hr] at h; simp at h
  · obtain ⟨q', w, hδ, _⟩ := rawR_some _ r hr
    simp [isRe, hδ]

theorem isLe_of {q : Nat} (M : Machine q) (s : Fin q) (b : Fin 2)
    (h : (resL M (2 * s.val + b.val)).isSome = true) : isLe M s b = true := by
  rw [resL_eq] at h
  rcases hr : rawL (M.δ s (.work b)) with _ | r
  · rw [hr] at h; simp at h
  · obtain ⟨q', w, hδ, _⟩ := rawL_some _ r hr
    simp [isLe, hδ]

/-- In a balanced table every work entry moves (and writes a work symbol). -/
theorem bal_entries {n : Nat} (M : Machine n) (hb : Balanced M) :
    ∀ e, e < 2 * n → ((resR M e).isSome || (resL M e).isSome) = true := by
  have h1 : nR M ≤ cnt (fun e => (resR M e).isSome) (2 * n) :=
    cnt_image _ _ _ _ (fun k _ hk => by simpa [sigR] using hk)
  have h2 : nL M ≤ cnt (fun e => (resL M e).isSome) (2 * n) :=
    cnt_image _ _ _ _ (fun k _ hk => by simpa [sigL] using hk)
  have h3 := cnt_or _ _ (resR_resL M) (2 * n)
  obtain ⟨ha, hb'⟩ := hb
  apply cnt_all
  omega

theorem step_of_L {q : Nat} (M : Machine q) (c : Config q) (b : Fin 2) (q' : Fin q) (w : Fin 2)
    (hp : c.head ≠ 0) (hb : c.tape[c.head - 1]? = some b)
    (hδ : M.δ c.state (.work b) = some (q', .work w, .L)) :
    step M c = some ⟨q', c.head - 1, c.tape.set (c.head - 1) w⟩ := by
  unfold step
  rw [read_work c b hp hb, hδ]
  simp [hp]

theorem step_of_R {q : Nat} (M : Machine q) (c : Config q) (b : Fin 2) (q' : Fin q) (w : Fin 2)
    (hp : c.head ≠ 0) (hl : c.head ≤ c.tape.length) (hb : c.tape[c.head - 1]? = some b)
    (hδ : M.δ c.state (.work b) = some (q', .work w, .R)) :
    step M c = some ⟨q', c.head + 1, c.tape.set (c.head - 1) w⟩ := by
  unfold step
  rw [read_work c b hp hb, hδ]
  simp [hl]

theorem step_L_full {q : Nat} (M : Machine q) (c d : Config q) (b : Fin 2) (hp : c.head ≠ 0)
    (hb : c.tape[c.head - 1]? = some b) (hs : step M c = some d) (hd : d.head + 1 = c.head) :
    ∃ w : Fin 2, M.δ c.state (.work b) = some (d.state, .work w, .L) := by
  unfold step at hs
  rw [read_work c b hp hb] at hs
  rcases hδ : M.δ c.state (.work b) with _ | ⟨q', s, dir⟩
  · simp [hδ] at hs
  · rw [hδ] at hs
    cases s with
    | lend => simp at hs
    | rend => simp at hs
    | work w =>
      cases dir with
      | R => simp at hs; obtain ⟨_, hs⟩ := hs; subst hs; simp at hd; omega
      | L => simp [hp] at hs; subst hs; exact ⟨w, rfl⟩

theorem step_R_full {q : Nat} (M : Machine q) (c d : Config q) (b : Fin 2) (hp : c.head ≠ 0)
    (hb : c.tape[c.head - 1]? = some b) (hs : step M c = some d) (hd : d.head = c.head + 1) :
    ∃ w : Fin 2, M.δ c.state (.work b) = some (d.state, .work w, .R) := by
  unfold step at hs
  rw [read_work c b hp hb] at hs
  rcases hδ : M.δ c.state (.work b) with _ | ⟨q', s, dir⟩
  · simp [hδ] at hs
  · rw [hδ] at hs
    cases s with
    | lend => simp at hs
    | rend => simp at hs
    | work w =>
      cases dir with
      | L => simp [hp] at hs; subst hs; simp at hd
      | R => simp at hs; obtain ⟨_, hs⟩ := hs; subst hs; exact ⟨w, rfl⟩

/-- Halting on a marker depends only on the state (and the marker). -/
theorem marker_halt {q : Nat} (M : Machine q) (c d : Config q) (hs : step M c = none)
    (hst : d.state = c.state) (hh : d.head = c.head) (hl : d.tape.length = c.tape.length)
    (hm : c.head = 0 ∨ c.head = c.tape.length + 1) : step M d = none := by
  rcases hm with h0 | hn
  · have rc : DLBAParity.read c = .lend := by simp [DLBAParity.read, h0]
    have rd : DLBAParity.read d = .lend := by simp [DLBAParity.read, hh, h0]
    unfold step at hs ⊢
    rw [rc] at hs; rw [rd, hst]
    rcases hδ : M.δ c.state .lend with _ | ⟨q', s, dir⟩
    · simp
    · rw [hδ] at hs
      cases s <;> cases dir <;> simp_all
  · have rc : DLBAParity.read c = .rend := by simp [DLBAParity.read, hn]
    have rd : DLBAParity.read d = .rend := by simp [DLBAParity.read, hh, hn, hl]
    unfold step at hs ⊢
    rw [rc] at hs; rw [rd, hst]
    rcases hδ : M.δ c.state .rend with _ | ⟨q', s, dir⟩
    · simp
    · rw [hδ] at hs
      cases s <;> cases dir <;> simp_all

/-- Times with the head on cell `hv` inject into the configurations `(s, x)` with
`Q s x` (state `s`, tape number `x`). -/
theorem head_count {q : Nat} (cfg : Nat → Config q) (T L hv : Nat) (Q : Nat → Nat → Bool)
    (hlen : ∀ i, i < T → (cfg i).tape.length = L)
    (hinj : ∀ i j, i < j → j < T → cfg i ≠ cfg j)
    (hQ : ∀ i, i < T → (cfg i).head = hv → Q (cfg i).state.val (tapeNat (cfg i).tape) = true) :
    cnt (fun i => decide ((cfg i).head = hv)) T ≤ sumTo (fun s => cnt (Q s) (2 ^ L)) q := by
  rw [← cnt_mul_div Q (2 ^ L) q]
  let P : Nat → Bool := fun k => Q (k / 2 ^ L) (k % 2 ^ L)
  let code : Nat → Nat := fun i => (cfg i).state.val * 2 ^ L + tapeNat (cfg i).tape
  have htl : ∀ i, i < T → tapeNat (cfg i).tape < 2 ^ L := by
    intro i hi; have := tapeNat_lt (cfg i).tape; rw [hlen i hi] at this; exact this
  have hPc : ∀ i, i < T → (cfg i).head = hv → P (code i) = true := by
    intro i hi hh
    obtain ⟨e1, e2⟩ := div_mod_of (s := (cfg i).state.val) (htl i hi)
    simp only [P, code, e1, e2]
    exact hQ i hi hh
  apply cnt_pigeon _ (fun i => cnt P (code i))
  · intro i hi hs
    simp only [decide_eq_true_eq] at hs
    exact cnt_lt_of P _ _ (mul_add_lt (cfg i).state.isLt (htl i hi)) (hPc i hi hs)
  · intro i j hi hj hsi hsj he
    simp only [decide_eq_true_eq] at hsi hsj
    have hc : code i = code j := by
      rcases Nat.lt_trichotomy (code i) (code j) with h | h | h
      · have := cnt_lt_of P _ _ h (hPc i hi hsi); omega
      · exact h
      · have := cnt_lt_of P _ _ h (hPc j hj hsj); omega
    obtain ⟨hs, ht⟩ := mul_add_inj (htl i hi) (htl j hj) hc
    have htape := tapeNat_inj _ _ (by rw [hlen i hi, hlen j hj]) ht
    have hcf : cfg i = cfg j := by
      have e1 : cfg i = ⟨(cfg i).state, (cfg i).head, (cfg i).tape⟩ := rfl
      have e2 : cfg j = ⟨(cfg j).state, (cfg j).head, (cfg j).tape⟩ := rfl
      rw [e1, e2, Fin.ext hs, hsi, hsj, htape]
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd hcf (hinj i j h hj)
    · exact h
    · exact absurd hcf.symm (hinj j i h hi)

/-- Arrival by a right move from work cell `p`. -/
theorem arrive_R {q : Nat} (M : Machine q) (c d : Config q) (L p : Nat) (hl : c.tape.length = L)
    (hs : step M c = some d) (hc : c.head = p) (hp1 : 1 ≤ p) (hpL : p ≤ L) (hd : d.head = p + 1) :
    sigR M (2 * d.state.val + bit (tapeNat d.tape) (p - 1)) = true := by
  obtain ⟨b, hb⟩ := exists_get c.tape (p - 1) (by omega)
  obtain ⟨w, hw, hsig⟩ := step_R_post M c d b (by omega) (by rw [hc]; exact hb) hs (by omega)
  rw [hc] at hw
  rw [tapeNat_bit _ _ _ hw]; exact hsig

/-- Arrival by a left move from work cell `p + 1`. -/
theorem arrive_L {q : Nat} (M : Machine q) (c d : Config q) (L p : Nat) (hl : c.tape.length = L)
    (hs : step M c = some d) (hc : c.head = p + 1) (hpL : p + 1 ≤ L) (hd : d.head = p) :
    sigL M (2 * d.state.val + bit (tapeNat d.tape) p) = true := by
  obtain ⟨b, hb⟩ := exists_get c.tape p (by omega)
  obtain ⟨w, hw, hsig⟩ := step_L_post M c d b (by omega) (by rw [hc]; exact hb) hs (by omega)
  rw [hc] at hw
  simp only [Nat.add_sub_cancel] at hw
  rw [tapeNat_bit _ _ _ hw]; exact hsig

end ChampStab
namespace ChampStab
open DLBAParity DP017

/-! ## T5: per-state quantities -/

/-- Number of `w ∈ {0,1}` with `f (2 s + w)`: for `f = sigR M` this is `a_s`, the number of
right signatures into state `s`; for `f = sigL M` it is `b_s`. -/
def pr (f : Nat → Bool) (s : Nat) : Nat := b2n (f (2 * s)) + b2n (f (2 * s + 1))

/-- `4 (1 - g_s) = (2 - a_s)(2 - b_s)`. -/
def Wq {q : Nat} (M : Machine q) (s : Nat) : Nat := (2 - pr (sigR M) s) * (2 - pr (sigL M) s)

/-- State `s` is pure: type `(2,0)` or `(0,2)`. -/
def Pure {q : Nat} (M : Machine q) (s : Nat) : Prop :=
  (pr (sigR M) s = 2 ∧ pr (sigL M) s = 0) ∨ (pr (sigR M) s = 0 ∧ pr (sigL M) s = 2)

/-- Work entry `e` moves left into state `X`. -/
def intoL {q : Nat} (M : Machine q) (X e : Nat) : Bool :=
  match resL M e with
  | some r => decide (r / 2 = X)
  | none => false

/-- Work entry `e` moves right into state `X`. -/
def intoR {q : Nat} (M : Machine q) (X e : Nat) : Bool :=
  match resR M e with
  | some r => decide (r / 2 = X)
  | none => false

theorem pr_le (f : Nat → Bool) (s : Nat) : pr f s ≤ 2 := by
  have := b2n_le (f (2 * s)); have := b2n_le (f (2 * s + 1)); unfold pr; omega

theorem pr_pos (f : Nat → Bool) (s w : Nat) (hw : w < 2) (h : f (2 * s + w) = true) : 1 ≤ pr f s := by
  unfold pr
  rcases (by omega : w = 0 ∨ w = 1) with e | e <;> subst e
  · simp at h; simp [h, b2n]
  · simp [h, b2n]

theorem sum_pr (f : Nat → Bool) (m : Nat) : sumTo (pr f) m = cnt f (2 * m) := (cnt_pair f m).symm

theorem intoL_step {q : Nat} (M : Machine q) (s : Fin q) (b : Fin 2) (X : Nat)
    (h : intoL M X (2 * s.val + b.val) = true) :
    ∃ (q' : Fin q) (w : Fin 2), M.δ s (.work b) = some (q', .work w, .L) ∧ q'.val = X := by
  unfold intoL at h
  rw [resL_eq] at h
  rcases hr : rawL (M.δ s (.work b)) with _ | r
  · rw [hr] at h; simp at h
  · obtain ⟨q', w, hδ, hr'⟩ := rawL_some _ r hr
    rw [hr] at h; simp at h
    exact ⟨q', w, hδ, by have := w.isLt; omega⟩

theorem intoR_step {q : Nat} (M : Machine q) (s : Fin q) (b : Fin 2) (X : Nat)
    (h : intoR M X (2 * s.val + b.val) = true) :
    ∃ (q' : Fin q) (w : Fin 2), M.δ s (.work b) = some (q', .work w, .R) ∧ q'.val = X := by
  unfold intoR at h
  rw [resR_eq] at h
  rcases hr : rawR (M.δ s (.work b)) with _ | r
  · rw [hr] at h; simp at h
  · obtain ⟨q', w, hδ, hr'⟩ := rawR_some _ r hr
    rw [hr] at h; simp at h
    exact ⟨q', w, hδ, by have := w.isLt; omega⟩

theorem intoL_of {q : Nat} (M : Machine q) (s : Fin q) (b : Fin 2) (q' : Fin q) (w : Fin 2)
    (hδ : M.δ s (.work b) = some (q', .work w, .L)) : intoL M q'.val (2 * s.val + b.val) = true := by
  unfold intoL; rw [resL_of M s b q' w hδ]; simp; have := w.isLt; omega

theorem intoR_of {q : Nat} (M : Machine q) (s : Fin q) (b : Fin 2) (q' : Fin q) (w : Fin 2)
    (hδ : M.δ s (.work b) = some (q', .work w, .R)) : intoR M q'.val (2 * s.val + b.val) = true := by
  unfold intoR; rw [resR_of M s b q' w hδ]; simp; have := w.isLt; omega

/-! ## Per-state counts -/

theorem cnt_sig1 (f : Nat → Bool) (s n j : Nat) (hj : j < n) :
    cnt (fun x => f (2 * s + bit x j)) (2 ^ n) = pr f s * 2 ^ (n - 1) := by
  have := cnt_bit1 (fun a => f (2 * s + a)) n j hj
  simp only [Nat.add_zero] at this
  rw [this]; rfl

theorem cnt_sig1X (f : Nat → Bool) (X s n j : Nat) (hj : j < n) :
    cnt (fun x => f (2 * s + bit x j) && !decide (s = X)) (2 ^ n) =
      (if s = X then 0 else pr f s) * 2 ^ (n - 1) := by
  have := cnt_bit1 (fun a => f (2 * s + a) && !decide (s = X)) n j hj
  simp only [Nat.add_zero] at this
  rw [this]
  by_cases e : s = X
  · simp [e, b2n]
  · simp [e, pr]

theorem cnt_not1 (g : Nat → Bool) (s n j : Nat) (hj : j < n) :
    cnt (fun x => !g (2 * s + bit x j)) (2 ^ n) + pr g s * 2 ^ (n - 1) = 2 * 2 ^ (n - 1) := by
  have := cnt_bit1 (fun a => !g (2 * s + a)) n j hj
  simp only [Nat.add_zero] at this
  rw [this, ← Nat.add_mul]
  congr 1
  unfold pr
  cases g (2 * s) <;> cases g (2 * s + 1) <;> rfl

theorem cnt_mid {q : Nat} (M : Machine q) (s n j k : Nat) (hjk : j < k) (hk : k < n) :
    cnt (fun x => sigR M (2 * s + bit x j) || sigL M (2 * s + bit x k)) (2 ^ n) +
      Wq M s * 2 ^ (n - 2) = 4 * 2 ^ (n - 2) := by
  have := cnt_bit2 (fun a b => sigR M (2 * s + a) || sigL M (2 * s + b)) n j k hjk hk
  simp only [Nat.add_zero] at this
  rw [this, ← Nat.add_mul]
  congr 1
  unfold Wq pr
  cases sigR M (2 * s) <;> cases sigR M (2 * s + 1) <;> cases sigL M (2 * s) <;>
    cases sigL M (2 * s + 1) <;> rfl

theorem Wq_le {q : Nat} (M : Machine q) (s : Nat) : Wq M s ≤ 4 := by
  unfold Wq
  have := Nat.mul_le_mul (Nat.sub_le 2 (pr (sigR M) s)) (Nat.sub_le 2 (pr (sigL M) s))
  simpa using this

theorem ring1 (m v : Nat) :
    (m + 2) * (m + 2 + 1) * (4 * v) = m * ((m + 2) * (4 * v)) + 12 * (m + 2) * v := by
  grind

theorem t5_arith (t T n m Mid SW v C0 C1 Cn Cn1 : Nat) (hm : n = m + 2) (hT : t = T + 1)
    (hsplit : T ≤ C0 + C1 + m * Mid + Cn + Cn1)
    (hends : C0 + C1 + Cn + Cn1 + 4 * v ≤ 12 * n * v)
    (hMid : Mid + SW * v = n * (4 * v)) :
    t + 4 * v + m * v * SW ≤ n * (n + 1) * (4 * v) + 1 := by
  subst hm hT
  have h1 : m * Mid + m * (SW * v) = m * ((m + 2) * (4 * v)) := by rw [← Nat.mul_add, hMid]
  have e1 : m * v * SW = m * (SW * v) := by grind
  have e2 := ring1 m v
  omega

end ChampStab
namespace ChampStab
open DLBAParity DP017

/-- **T5 (general form).** A balanced table (`A = B = n`), `n ≥ 3`, from the busy beaver
start: `t ≤ n(n+1)2ⁿ - (n-2)·2^(n-2)·Σ_q (2-a_q)(2-b_q) - 2ⁿ + 1`, i.e. with
`S = Σ_q (1 - g_q) = Σ_q (2-a_q)(2-b_q)/4` the paper's `n(n+1)2ⁿ - (n-2)2ⁿS - 2ⁿ + 1`. -/
theorem t5_gen (n : Nat) (h : 0 < n) (hn : 3 ≤ n) (M : Machine n) (t : Nat)
    (hbal : Balanced M) (hh : HaltsAt M (bbStart n h) t) :
    t + 2 ^ n + (n - 2) * 2 ^ (n - 2) * sumTo (Wq M) n ≤ n * (n + 1) * 2 ^ n + 1 := by
  obtain ⟨h0, hstep, hstop, hvalid, hnorep⟩ :=
    run_facts M (bbStart n h) n ⟨by simp [bbStart], by simp [bbStart]⟩ t hh
  generalize cfgOf M (bbStart n h) = cfg at h0 hstep hstop hvalid hnorep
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
  have hends : C 0 + C 1 + C n + C (n + 1) + 2 * u ≤ 6 * n * u := by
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
              !decide (s = X.val)) (2 ^ n)) n + u := by
              apply Nat.add_le_add_right
              apply head_count cfg T n 0 _ hlenT hinjT
              intro i hi hh'
              have h1 := vL0 i (by omega) hh'
              have h2 := nX i (by omega) (by rw [hh', hL])
              have h3 : (cfg i).state.val ≠ X.val := fun e => h2 (Fin.ext e)
              simp [h1, h3]
          _ ≤ sumTo (fun s => pr (sigL M) s * u) n := by
              apply sumTo_le_minus _ _ X.val u n _ X.isLt
              · rw [cnt_sig1X _ _ _ n 0 (by omega)]; simp
                have := pr_pos (sigL M) X.val w.val w.isLt hsigX
                have := Nat.mul_le_mul_right u this; omega
              · intro s _
                rw [cnt_sig1X _ _ _ n 0 (by omega)]
                show _ ≤ _ * 2 ^ (n - 1)
                split <;> simp
          _ = n * u := sL
      have C1' : C 1 + u ≤ n * (2 * u) := by
        calc C 1 + u ≤ sumTo (fun s => cnt (fun x => !intoL M X.val (2 * s + bit x 0)) (2 ^ n)) n + u := by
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
          _ ≤ sumTo (fun _ => 2 * u) n := by
              apply sumTo_le_minus _ _ (cfg (t - 1)).state.val u n _ (cfg (t - 1)).state.isLt
              · have := cnt_not1 (intoL M X.val) (cfg (t - 1)).state.val n 0 (by omega)
                change _ + _ * u = 2 * u at this
                have := pr_pos (intoL M X.val) _ b0.val b0.isLt hintoX
                have := Nat.mul_le_mul_right u this; omega
              · intro s _
                have := cnt_not1 (intoL M X.val) s n 0 (by omega)
                change _ + _ * u = 2 * u at this; omega
          _ = n * (2 * u) := sumTo_const _ _
      have e1 : n * (2 * u) = 2 * (n * u) := Nat.mul_left_comm _ _ _
      have e2 : 6 * n * u = 6 * (n * u) := Nat.mul_assoc _ _ _
      omega
    · -- right marker
      have h1 : (cfg (t - 1)).head = n := by omega
      obtain ⟨b0, hb0⟩ := exists_get (cfg (t - 1)).tape (n - 1) (by rw [hlen (t - 1) (by omega)]; omega)
      obtain ⟨w, hδ⟩ := step_R_full M (cfg (t - 1)) (cfg t) b0 (by omega) (by rw [h1]; exact hb0)
        hlast (by omega)
      have hsigX := sigR_of M _ b0 _ w hδ
      have hintoX := intoR_of M _ b0 _ w hδ
      have Cn1' : C (n + 1) + u ≤ n * u := by
        calc C (n + 1) + u ≤ sumTo (fun s => cnt (fun x => sigR M (2 * s + bit x (n - 1)) &&
              !decide (s = X.val)) (2 ^ n)) n + u := by
              apply Nat.add_le_add_right
              apply head_count cfg T n (n + 1) _ hlenT hinjT
              intro i hi hh'
              have h1 := vRn i (by omega) hh'
              have h2 := nX i (by omega) (by rw [hh', hR])
              have h3 : (cfg i).state.val ≠ X.val := fun e => h2 (Fin.ext e)
              simp [h1, h3]
          _ ≤ sumTo (fun s => pr (sigR M) s * u) n := by
              apply sumTo_le_minus _ _ X.val u n _ X.isLt
              · rw [cnt_sig1X _ _ _ n (n - 1) (by omega)]; simp
                have := pr_pos (sigR M) X.val w.val w.isLt hsigX
                have := Nat.mul_le_mul_right u this; omega
              · intro s _
                rw [cnt_sig1X _ _ _ n (n - 1) (by omega)]
                show _ ≤ _ * 2 ^ (n - 1)
                split <;> simp
          _ = n * u := sR
      have Cn' : C n + u ≤ n * (2 * u) := by
        calc C n + u ≤ sumTo (fun s => cnt (fun x => !intoR M X.val (2 * s + bit x (n - 1))) (2 ^ n)) n + u := by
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
          _ ≤ sumTo (fun _ => 2 * u) n := by
              apply sumTo_le_minus _ _ (cfg (t - 1)).state.val u n _ (cfg (t - 1)).state.isLt
              · have := cnt_not1 (intoR M X.val) (cfg (t - 1)).state.val n (n - 1) (by omega)
                change _ + _ * u = 2 * u at this
                have := pr_pos (intoR M X.val) _ b0.val b0.isLt hintoX
                have := Nat.mul_le_mul_right u this; omega
              · intro s _
                have := cnt_not1 (intoR M X.val) s n (n - 1) (by omega)
                change _ + _ * u = 2 * u at this; omega
          _ = n * (2 * u) := sumTo_const _ _
      have e1 : n * (2 * u) = 2 * (n * u) := Nat.mul_left_comm _ _ _
      have e2 : 6 * n * u = 6 * (n * u) := Nat.mul_assoc _ _ _
      omega
  -- assembly
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hnm : n - 2 = m := by omega
  show t + 2 ^ n + (n - 2) * v * sumTo (Wq M) n ≤ n * (n + 1) * 2 ^ n + 1
  rw [h2n, hnm]
  have hends' : C 0 + C 1 + C n + C (n + 1) + 4 * v ≤ 12 * n * v := by
    rw [hu] at hends; have := hends; grind
  have hsplit' : T ≤ C 0 + C 1 + m * Mid + C n + C (n + 1) := by
    rw [hpart, hnm] at hsplit; exact hsplit
  have := t5_arith t T n m Mid (sumTo (Wq M) n) v (C 0) (C 1) (C n) (C (n + 1)) hm
    (by omega) hsplit' hends' hMid
  exact this

end ChampStab
namespace ChampStab
open DLBAParity DP017

theorem sumTo_all2 (f : Nat → Nat) (m : Nat) (hge : ∀ s, s < m → 2 ≤ f s) (hs : sumTo f m ≤ 2 * m) :
    ∀ s, s < m → f s = 2 := by
  intro s hsm
  rcases Nat.lt_or_ge 2 (f s) with h | h
  · exfalso
    have := sumTo_le_minus (fun _ => 2) f s 1 m (fun j hj => hge j hj) hsm (by simp; omega)
    rw [sumTo_const] at this
    omega
  · have := hge s hsm; omega

theorem sumTo_mod2 (f g : Nat → Nat) : ∀ m, (∀ s, s < m → f s % 2 = g s % 2) →
    sumTo f m % 2 = sumTo g m % 2 := by
  intro m; induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    have := ih (fun s hs => h s (by omega))
    have := h m (by omega)
    simp only [sumTo]
    omega

/-- The combinatorial step of T5: `Σ a = Σ b = n` (even), all `a_s, b_s ≤ 2`, and some
state is not of type `(2,0)` or `(0,2)`: then `Σ (2-a_s)(2-b_s) ≥ 2`, i.e. `S ≥ 1/2`. -/
theorem sumW_ge2 (a b : Nat → Nat) (n : Nat) (ha : ∀ s, s < n → a s ≤ 2) (hb : ∀ s, s < n → b s ≤ 2)
    (hA : sumTo a n = n) (hB : sumTo b n = n) (hev : n % 2 = 0) (s0 : Nat) (hs0 : s0 < n)
    (himp : ¬ ((a s0 = 2 ∧ b s0 = 0) ∨ (a s0 = 0 ∧ b s0 = 2))) :
    2 ≤ sumTo (fun s => (2 - a s) * (2 - b s)) n := by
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
    have h1 : 1 ≤ (2 - a s0) * (2 - b s0) := by
      have := h2 s0 hs0; have := ha s0 hs0
      have e1 : a s0 = 1 := by omega
      have e2 : b s0 = 1 := by omega
      simp [e1, e2]
    have := sumTo_term (fun s => (2 - a s) * (2 - b s)) s0 n hs0
    omega

/-- **T5 (even n).** A balanced table with an impure state, `n ≥ 3` even, halts within
`(n² + n/2)·2ⁿ + 1` steps; stated without fractions as `2t ≤ (2n² + n)·2ⁿ + 2`. -/
theorem t5_even (n : Nat) (h : 0 < n) (hn : 3 ≤ n) (hev : n % 2 = 0) (M : Machine n) (t : Nat)
    (hbal : Balanced M) (himp : ∃ s, s < n ∧ ¬ Pure M s) (hh : HaltsAt M (bbStart n h) t) :
    2 * t ≤ (2 * n * n + n) * 2 ^ n + 2 := by
  have hg := t5_gen n h hn M t hbal hh
  obtain ⟨s0, hs0, hns⟩ := himp
  have hW : 2 ≤ sumTo (Wq M) n :=
    sumW_ge2 (pr (sigR M)) (pr (sigL M)) n (fun s _ => pr_le _ s) (fun s _ => pr_le _ s)
      (by rw [sum_pr]; exact hbal.1) (by rw [sum_pr]; exact hbal.2) hev s0 hs0 hns
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hv : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  simp only [Nat.add_sub_cancel] at hg
  rw [hv] at hg ⊢
  generalize 2 ^ m = v at hg ⊢
  generalize sumTo (Wq M) (m + 2) = W at hg hW
  have k1 : m * v * 2 ≤ m * v * W := Nat.mul_le_mul_left _ hW
  have e1 : (m + 2) * (m + 2 + 1) * (4 * v) = 4 * (m * m * v) + 20 * (m * v) + 24 * v := by grind
  have e2 : (2 * (m + 2) * (m + 2) + (m + 2)) * (4 * v) = 8 * (m * m * v) + 36 * (m * v) + 40 * v := by
    grind
  omega

end ChampStab

