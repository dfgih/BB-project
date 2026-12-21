import DLBAParity.Lemmas
import DLBAProofs.InteriorHaltsShorter

/-!
# Upper bounds T2, T4, T5 for `BB_DLBA(n, 2)` (groundwork for DP-011)

Everything is in namespace `Stab`, on top of the `DP017` interior-halt machinery of
`DLBAProofs.InteriorHaltsShorter`.  Main results (all in the OpenBeaver DLBA model):
* `Stab.t2`  : an `n`-state machine that is not balanced halts from `bbStart n _` within `(n*n+1)*2^n` steps;
* `Stab.t5_even` : a balanced machine with a non-pure state halts within `(2*n*n+n)*2^n + ...` steps (even `n`);
* `Stab.t4_bb` : a balanced machine all of whose states are pure halts from `bbStart n _` within
  `(n*n+n-4)*2^n + 2*n + 3` steps (`n ≥ 3`), at either end marker.
Together with the lower bound `evenFam` (in `InteriorHaltsShorter`) these give `BB_DLBA(n,2) = (n^2+n-4)2^n+2n+3`
for even `n ≥ 8` (see `DLBAProofs.EvenBB`).
Written by Claude (Anthropic) agents for a user, see the pull request.
-/

namespace Stab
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

end Stab
namespace Stab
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

end Stab
namespace Stab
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

end Stab
namespace Stab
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

end Stab
namespace Stab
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

end Stab
namespace Stab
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

end Stab
namespace Stab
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

end Stab

#print axioms Stab.t2
#print axioms Stab.t5_gen
#print axioms Stab.t5_even
/-! T4 — Lemma 1: graph structure of the step map on V' (RC machines). -/
namespace Stab
open DLBAParity DP017

theorem cnt_mono_pred (f g : Nat → Bool) (h : ∀ k, f k = true → g k = true) :
    ∀ N, cnt f N ≤ cnt g N := by
  intro N; induction N with
  | zero => simp [cnt]
  | succ N ih =>
    simp only [cnt]; have := h N
    cases hf : f N <;> cases hg : g N <;> simp_all <;> omega

theorem cnt_single (k : Nat) : ∀ m, cnt (fun x => decide (x = k)) m = if k < m then 1 else 0 := by
  intro m; induction m with
  | zero => simp [cnt]
  | succ m ih =>
    simp only [cnt, ih]
    by_cases h1 : k < m
    · have : m ≠ k := by omega
      simp [h1, this]; omega
    · by_cases h2 : m = k
      · subst h2; simp
      · have : ¬ k < m + 1 := by omega
        simp [h1, h2, this]

/-! ### L1.0 -/
def isRst {q : Nat} (M : Machine q) (s : Nat) : Prop := pr (sigR M) s = 2 ∧ pr (sigL M) s = 0
def isLst {q : Nat} (M : Machine q) (s : Nat) : Prop := pr (sigR M) s = 0 ∧ pr (sigL M) s = 2

instance {q : Nat} (M : Machine q) (s : Nat) : Decidable (isRst M s) := by unfold isRst; infer_instance
instance {q : Nat} (M : Machine q) (s : Nat) : Decidable (isLst M s) := by unfold isLst; infer_instance

theorem rst_not_lst {q : Nat} (M : Machine q) (s : Nat) : ¬ (isRst M s ∧ isLst M s) := by
  rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; omega

/-! ### H0: uniqueness of the entry with a given signature -/
theorem resR_inj {n : Nat} (M : Machine n) (hb : Balanced M) (e e' k : Nat)
    (he : e < 2 * n) (he' : e' < 2 * n) (h1 : resR M e = some k) (h2 : resR M e' = some k) : e = e' := by
  classical
  apply Classical.byContradiction; intro hne
  let r' : Nat → Option Nat := fun x => if x = e' then none else resR M x
  have hA : nR M ≤ cnt (fun x => (r' x).isSome) (2 * n) := by
    apply cnt_image
    intro k' _ hk'
    simp only [sigR, decide_eq_true_eq] at hk'
    obtain ⟨x, hx, hrx⟩ := hk'
    by_cases hxe : x = e'
    · subst hxe; rw [h2] at hrx; cases hrx
      exact ⟨e, he, by simp [r', hne, h1]⟩
    · exact ⟨x, hx, by simp [r', hxe, hrx]⟩
  have hB : nL M ≤ cnt (fun e => (resL M e).isSome) (2 * n) :=
    cnt_image _ _ _ _ (fun k _ hk => by simpa [sigL] using hk)
  have hd : ∀ x, ¬ ((r' x).isSome = true ∧ decide (x = e') = true) := by
    intro x ⟨h, h'⟩; simp at h'; subst h'; simp [r'] at h
  have h3 := cnt_or _ _ hd (2 * n)
  have h4 := cnt_single e' (2 * n)
  rw [if_pos he'] at h4
  have h5 : cnt (fun x => (r' x).isSome || decide (x = e')) (2 * n) ≤
      cnt (fun e => (resR M e).isSome) (2 * n) := by
    apply cnt_mono_pred; intro x hx
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
    rcases hx with hx | hx
    · by_cases hxe : x = e' <;> simp_all [r']
    · subst hx; simp [h2]
  have h6 := cnt_or _ _ (resR_resL M) (2 * n)
  have h7 := cnt_le (fun e => (resR M e).isSome || (resL M e).isSome) (2 * n)
  obtain ⟨ha, hb'⟩ := hb
  omega

theorem resL_inj {n : Nat} (M : Machine n) (hb : Balanced M) (e e' k : Nat)
    (he : e < 2 * n) (he' : e' < 2 * n) (h1 : resL M e = some k) (h2 : resL M e' = some k) : e = e' := by
  classical
  apply Classical.byContradiction; intro hne
  let r' : Nat → Option Nat := fun x => if x = e' then none else resL M x
  have hA : nL M ≤ cnt (fun x => (r' x).isSome) (2 * n) := by
    apply cnt_image
    intro k' _ hk'
    simp only [sigL, decide_eq_true_eq] at hk'
    obtain ⟨x, hx, hrx⟩ := hk'
    by_cases hxe : x = e'
    · subst hxe; rw [h2] at hrx; cases hrx
      exact ⟨e, he, by simp [r', hne, h1]⟩
    · exact ⟨x, hx, by simp [r', hxe, hrx]⟩
  have hB : nR M ≤ cnt (fun e => (resR M e).isSome) (2 * n) :=
    cnt_image _ _ _ _ (fun k _ hk => by simpa [sigR] using hk)
  have hd : ∀ x, ¬ ((r' x).isSome = true ∧ decide (x = e') = true) := by
    intro x ⟨h, h'⟩; simp at h'; subst h'; simp [r'] at h
  have h3 := cnt_or _ _ hd (2 * n)
  have h4 := cnt_single e' (2 * n)
  rw [if_pos he'] at h4
  have h5 : cnt (fun x => (r' x).isSome || decide (x = e')) (2 * n) ≤
      cnt (fun e => (resL M e).isSome) (2 * n) := by
    apply cnt_mono_pred; intro x hx
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
    rcases hx with hx | hx
    · by_cases hxe : x = e' <;> simp_all [r']
    · subst hx; simp [h2]
  have h6 := cnt_or _ _ (resR_resL M) (2 * n)
  have h7 := cnt_le (fun e => (resR M e).isSome || (resL M e).isSome) (2 * n)
  obtain ⟨ha, hb'⟩ := hb
  omega

end Stab
/-! T4 — Lemma 1 (L1.1–L1.4): signatures, uniqueness, kinds of moves, V', closure. -/
namespace Stab
open DLBAParity DP017

theorem idx_split {n : Nat} (e : Nat) (he : e < 2 * n) :
    ∃ (p : Fin n) (b : Fin 2), e = 2 * p.val + b.val :=
  ⟨⟨e / 2, by omega⟩, ⟨e % 2, by omega⟩, by simp; omega⟩

theorem sig_entry_R {n : Nat} (M : Machine n) (k : Nat) (h : sigR M k = true) :
    ∃ (p : Fin n) (b : Fin 2) (q' : Fin n) (w : Fin 2),
      M.δ p (.work b) = some (q', .work w, .R) ∧ k = 2 * q'.val + w.val := by
  simp only [sigR, decide_eq_true_eq] at h
  obtain ⟨e, he, hr⟩ := h
  obtain ⟨p, b, rfl⟩ := idx_split e he
  rw [resR_eq] at hr
  obtain ⟨q', w, hδ, hk⟩ := rawR_some _ _ hr
  exact ⟨p, b, q', w, hδ, hk⟩

theorem sig_entry_L {n : Nat} (M : Machine n) (k : Nat) (h : sigL M k = true) :
    ∃ (p : Fin n) (b : Fin 2) (q' : Fin n) (w : Fin 2),
      M.δ p (.work b) = some (q', .work w, .L) ∧ k = 2 * q'.val + w.val := by
  simp only [sigL, decide_eq_true_eq] at h
  obtain ⟨e, he, hr⟩ := h
  obtain ⟨p, b, rfl⟩ := idx_split e he
  rw [resL_eq] at hr
  obtain ⟨q', w, hδ, hk⟩ := rawL_some _ _ hr
  exact ⟨p, b, q', w, hδ, hk⟩

theorem pr_two (f : Nat → Bool) (s : Nat) (h : pr f s = 2) (w : Nat) (hw : w < 2) :
    f (2 * s + w) = true := by
  unfold pr b2n at h
  rcases (by omega : w = 0 ∨ w = 1) with e | e <;> subst e <;>
    (revert h; cases f (2 * s) <;> cases f (2 * s + 1) <;> simp)

theorem pr_zero (f : Nat → Bool) (s : Nat) (h : pr f s = 0) (w : Nat) (hw : w < 2) :
    f (2 * s + w) = false := by
  unfold pr b2n at h
  rcases (by omega : w = 0 ∨ w = 1) with e | e <;> subst e <;>
    (revert h; cases f (2 * s) <;> cases f (2 * s + 1) <;> simp)

theorem fin2_eq_of {n : Nat} (q q' : Fin n) (w w' : Fin 2)
    (h : 2 * q.val + w.val = 2 * q'.val + w'.val) : q = q' ∧ w = w' := by
  have := w.isLt; have := w'.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-! ### L1.1 -/
theorem sig_exists_R {n : Nat} (M : Machine n) (s : Fin n) (hs : isRst M s.val) (w : Fin 2) :
    ∃ (p : Fin n) (b : Fin 2), M.δ p (.work b) = some (s, .work w, .R) := by
  obtain ⟨p, b, q', w', hδ, hk⟩ := sig_entry_R M _ (pr_two _ _ hs.1 w.val w.isLt)
  obtain ⟨rfl, rfl⟩ := fin2_eq_of _ _ _ _ hk.symm
  exact ⟨p, b, hδ⟩

theorem sig_exists_L {n : Nat} (M : Machine n) (s : Fin n) (hs : isLst M s.val) (w : Fin 2) :
    ∃ (p : Fin n) (b : Fin 2), M.δ p (.work b) = some (s, .work w, .L) := by
  obtain ⟨p, b, q', w', hδ, hk⟩ := sig_entry_L M _ (pr_two _ _ hs.2 w.val w.isLt)
  obtain ⟨rfl, rfl⟩ := fin2_eq_of _ _ _ _ hk.symm
  exact ⟨p, b, hδ⟩

/-! ### L1.2 -/
theorem entry_unique_R {n : Nat} (M : Machine n) (hb : Balanced M) (p p' : Fin n) (b b' : Fin 2)
    (s : Fin n) (w : Fin 2)
    (h1 : M.δ p (.work b) = some (s, .work w, .R)) (h2 : M.δ p' (.work b') = some (s, .work w, .R)) :
    p = p' ∧ b = b' := by
  have := resR_inj M hb _ _ _ (by have := p.isLt; have := b.isLt; omega)
    (by have := p'.isLt; have := b'.isLt; omega) (resR_of M p b s w h1) (resR_of M p' b' s w h2)
  exact fin2_eq_of _ _ _ _ this

theorem entry_unique_L {n : Nat} (M : Machine n) (hb : Balanced M) (p p' : Fin n) (b b' : Fin 2)
    (s : Fin n) (w : Fin 2)
    (h1 : M.δ p (.work b) = some (s, .work w, .L)) (h2 : M.δ p' (.work b') = some (s, .work w, .L)) :
    p = p' ∧ b = b' := by
  have := resL_inj M hb _ _ _ (by have := p.isLt; have := b.isLt; omega)
    (by have := p'.isLt; have := b'.isLt; omega) (resL_of M p b s w h1) (resL_of M p' b' s w h2)
  exact fin2_eq_of _ _ _ _ this

/-! ### L1.3 -/
def RC {n : Nat} (M : Machine n) : Prop := Balanced M ∧ ∀ s, s < n → Pure M s

theorem pure_cases {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (s : Fin n) :
    isRst M s.val ∨ isLst M s.val := hp s.val s.isLt

theorem rst_of_entry {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (p : Fin n) (b : Fin 2)
    (s : Fin n) (w : Fin 2) (h : M.δ p (.work b) = some (s, .work w, .R)) : isRst M s.val := by
  have := pr_pos _ _ _ w.isLt (sigR_of M p b s w h)
  rcases pure_cases M hp s with h' | h'
  · exact h'
  · unfold isLst at h'; omega

theorem lst_of_entry {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (p : Fin n) (b : Fin 2)
    (s : Fin n) (w : Fin 2) (h : M.δ p (.work b) = some (s, .work w, .L)) : isLst M s.val := by
  have := pr_pos _ _ _ w.isLt (sigL_of M p b s w h)
  rcases pure_cases M hp s with h' | h'
  · unfold isRst at h'; omega
  · exact h'

theorem into_Rst {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (c d : Config n) (b : Fin 2)
    (h0 : c.head ≠ 0) (hb : c.tape[c.head - 1]? = some b) (hs : step M c = some d)
    (hd : d.head = c.head + 1) : isRst M d.state.val := by
  obtain ⟨w, hδ⟩ := step_R_full M c d b h0 hb hs hd
  exact rst_of_entry M hp _ _ _ _ hδ

theorem into_Lst {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (c d : Config n) (b : Fin 2)
    (h0 : c.head ≠ 0) (hb : c.tape[c.head - 1]? = some b) (hs : step M c = some d)
    (hd : d.head + 1 = c.head) : isLst M d.state.val := by
  obtain ⟨w, hδ⟩ := step_L_full M c d b h0 hb hs hd
  exact lst_of_entry M hp _ _ _ _ hδ

/-! ### L1.4 -/
def InV {n : Nat} (M : Machine n) (c : Config n) : Prop :=
  c.tape.length = n ∧
  ((1 ≤ c.head ∧ c.head ≤ n) ∨ (c.head = 0 ∧ isLst M c.state.val) ∨ (c.head = n + 1 ∧ isRst M c.state.val))

theorem step_closed {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (c d : Config n)
    (hc : InV M c) (hs : step M c = some d) : InV M d := by
  obtain ⟨hlen, hcase⟩ := hc
  have hvalid := step_valid M n c d ⟨hlen, by omega⟩ hs
  refine ⟨hvalid.1, ?_⟩
  have hmv := step_moves M c d hs
  have hsn := c.state.isLt
  by_cases h0 : c.head = 0
  · left; omega
  by_cases hn1 : c.head = n + 1
  · left; omega
  obtain ⟨b, hb⟩ := exists_get c.tape (c.head - 1) (by omega)
  rcases hmv with hR | hL
  · by_cases hdn : d.head = n + 1
    · right; right; exact ⟨hdn, into_Rst M hp c d b h0 hb hs hR⟩
    · left; omega
  · by_cases hd0 : d.head = 0
    · right; left; exact ⟨hd0, into_Lst M hp c d b h0 hb hs hL.symm⟩
    · left; omega

end Stab
/-! T4 — list counting: pigeonhole, all tapes, first difference, sum_v2. -/
namespace Stab
open DLBAParity DP017

theorem nodup_len_le {α : Type} [DecidableEq α] : ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) →
    l1.length ≤ l2.length
  | [], _, _, _ => by simp
  | a :: l, l2, hn, hs => by
    rw [List.nodup_cons] at hn
    have ha : a ∈ l2 := hs a (by simp)
    have ih := nodup_len_le l (l2.erase a) hn.2 (fun x hx => by
      have hxa : x ≠ a := fun e => hn.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hxa).2 (hs x (by simp [hx])))
    have := List.length_erase_of_mem ha
    have : 0 < l2.length := List.length_pos_of_mem ha
    simp; omega

theorem nodup_map_on {α β : Type} (f : α → β) : ∀ (l : List α), l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
  intro l hn hf
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun ha hb hab e => hab (hf _ ha _ hb e)) hn

/-- All tapes of length `m`. -/
def allTapes : Nat → List (List (Fin 2))
  | 0 => [[]]
  | m + 1 => (allTapes m).map (List.cons 0) ++ (allTapes m).map (List.cons 1)

theorem allTapes_len : ∀ m, (allTapes m).length = 2 ^ m
  | 0 => rfl
  | m + 1 => by simp [allTapes, allTapes_len m]; omega

theorem mem_allTapes : ∀ (l : List (Fin 2)), l ∈ allTapes l.length
  | [] => by simp [allTapes]
  | a :: l => by
    simp only [allTapes, List.length_cons, List.mem_append, List.mem_map]
    have := mem_allTapes l
    rcases (by omega : a.val = 0 ∨ a.val = 1) with h | h
    · left; exact ⟨l, this, by congr; exact Fin.ext h.symm⟩
    · right; exact ⟨l, this, by congr; exact Fin.ext h.symm⟩

theorem mem_allTapes' (m : Nat) (l : List (Fin 2)) (h : l.length = m) : l ∈ allTapes m := by
  subst h; exact mem_allTapes l

theorem len_of_mem_allTapes : ∀ (m : Nat) (τ : List (Fin 2)), τ ∈ allTapes m → τ.length = m
  | 0, τ, h => by simp [allTapes] at h; subst h; rfl
  | m + 1, τ, h => by
    simp only [allTapes, List.mem_append, List.mem_map] at h
    rcases h with ⟨τ', h', rfl⟩ | ⟨τ', h', rfl⟩ <;> simp [len_of_mem_allTapes m τ' h']

theorem allTapes_nodup : ∀ m, (allTapes m).Nodup
  | 0 => by simp [allTapes]
  | m + 1 => by
    simp only [allTapes]
    rw [List.nodup_append]
    refine ⟨nodup_map_on _ _ (allTapes_nodup m) (by intro x _ y _ h; simpa using h),
      nodup_map_on _ _ (allTapes_nodup m) (by intro x _ y _ h; simpa using h), ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    obtain ⟨x, _, rfl⟩ := ha; obtain ⟨y, _, rfl⟩ := hb
    simp

/-- index of the first difference of two tapes (0 if none). -/
def fd : List (Fin 2) → List (Fin 2) → Nat
  | a :: l, b :: m => if a = b then fd l m + 1 else 0
  | _, _ => 0

def gv (e τ : List (Fin 2)) : Nat := if τ = e then 0 else 2 * fd τ e + 2
def gc (e τ : List (Fin 2)) : Nat := if τ = e then 0 else 1

theorem sum_map_append {α : Type} (f : α → Nat) (l1 l2 : List α) :
    ((l1 ++ l2).map f).sum = (l1.map f).sum + (l2.map f).sum := by
  induction l1 with
  | nil => simp
  | cons a l ih => simp [ih]; omega

theorem sum_map_add {α : Type} (f g : α → Nat) (l : List α) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; omega

theorem sum_map_const {α : Type} (c : Nat) (l : List α) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_mul]; omega

theorem sum_map_congr {α : Type} (f g : α → Nat) (l : List α) (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

/-- number of tapes other than `e`: `2^m - 1`. -/
theorem sum_gc : ∀ (e : List (Fin 2)), ((allTapes e.length).map (gc e)).sum + 1 = 2 ^ e.length
  | [] => by simp [allTapes, gc]
  | a :: e => by
    have ih := sum_gc e
    have hlen := allTapes_len e.length
    simp only [List.length_cons, allTapes, List.map_append, List.map_map]
    rw [List.sum_append]
    have h0 : ∀ (b : Fin 2), ((allTapes e.length).map (gc (a :: e) ∘ List.cons b)).sum =
        if b = a then ((allTapes e.length).map (gc e)).sum else 2 ^ e.length := by
      intro b
      split
      · subst b; apply sum_map_congr; intro x _; simp [gc]
      · rename_i hba
        rw [sum_map_congr _ (fun _ => 1) _ (fun x _ => by
          simp only [Function.comp, gc, List.cons.injEq]; rw [if_neg (fun h => hba h.1)])]
        rw [sum_map_const, hlen]; omega
    rw [h0 0, h0 1]
    rcases (by omega : a.val = 0 ∨ a.val = 1) with h | h
    · have e0 : (0 : Fin 2) = a := Fin.ext h.symm
      have e1 : ¬ (1 : Fin 2) = a := fun e => by rw [← e] at h; simp at h
      simp only [e0, e1, if_true, if_false]; rw [Nat.pow_succ]; omega
    · have e0 : ¬ (0 : Fin 2) = a := fun e => by rw [← e] at h; simp at h
      have e1 : (1 : Fin 2) = a := Fin.ext h.symm
      simp only [e0, e1, if_true, if_false]; rw [Nat.pow_succ]; omega

/-- **sum_v2** (H3): `Σ_{τ ≠ e} (2 fd(τ,e) + 2) + 2m + 4 = 4·2^m`. -/
theorem sum_v2 : ∀ (e : List (Fin 2)),
    ((allTapes e.length).map (gv e)).sum + 2 * e.length + 4 = 4 * 2 ^ e.length
  | [] => by simp [allTapes, gv]
  | a :: e => by
    have ih := sum_v2 e
    have hc := sum_gc e
    have hlen := allTapes_len e.length
    simp only [List.length_cons, allTapes, List.map_append, List.map_map]
    rw [List.sum_append]
    have h0 : ∀ (b : Fin 2), ((allTapes e.length).map (gv (a :: e) ∘ List.cons b)).sum =
        if b = a then ((allTapes e.length).map (gv e)).sum + 2 * ((allTapes e.length).map (gc e)).sum
        else 2 * 2 ^ e.length := by
      intro b
      split
      · subst b
        have : ∀ l : List (List (Fin 2)), 2 * (l.map (gc e)).sum = (l.map (fun x => 2 * gc e x)).sum := by
          intro l; induction l with
          | nil => simp
          | cons x l ih => simp [ih]; omega
        rw [this, ← sum_map_add]; apply sum_map_congr; intro x _
        simp only [Function.comp, gv, gc, List.cons.injEq, true_and, fd, if_true]
        split <;> omega
      · rename_i hba
        rw [sum_map_congr _ (fun _ => 2) _ (fun x _ => by
          simp only [Function.comp, gv, fd, List.cons.injEq]
          rw [if_neg (fun h => hba h.1), if_neg hba])]
        rw [sum_map_const, hlen]; omega
    rw [h0 0, h0 1]
    rcases (by omega : a.val = 0 ∨ a.val = 1) with h | h
    · have e0 : (0 : Fin 2) = a := Fin.ext h.symm
      have e1 : ¬ (1 : Fin 2) = a := fun e => by rw [← e] at h; simp at h
      simp only [e0, e1, if_true, if_false]; rw [Nat.pow_succ]; omega
    · have e0 : ¬ (0 : Fin 2) = a := fun e => by rw [← e] at h; simp at h
      have e1 : (1 : Fin 2) = a := Fin.ext h.symm
      simp only [e0, e1, if_true, if_false]; rw [Nat.pow_succ]; omega

end Stab
/-! T4 — L2/L3: predecessors inside V', uniqueness; size of V'. -/
namespace Stab
open DLBAParity DP017

theorem tape_reset (l : List (Fin 2)) (i : Nat) (b w : Fin 2) (h : l[i]? = some b) :
    (l.set i w).set i b = l := by
  apply List.ext_getElem?; intro j
  simp only [List.getElem?_set, List.length_set]
  by_cases hij : i = j
  · subst hij
    have : i < l.length := by
      rcases Nat.lt_or_ge i l.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at h; cases h
    simp [this]; rw [List.getElem?_eq_getElem this] at h; exact (Option.some.inj h).symm
  · simp [hij]

theorem set_self (l : List (Fin 2)) (i : Nat) (w : Fin 2) (h : l[i]? = some w) : l.set i w = l := by
  apply List.ext_getElem?; intro j
  simp only [List.getElem?_set]
  by_cases hij : i = j
  · subst hij
    have : i < l.length := by
      rcases Nat.lt_or_ge i l.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at h; cases h
    simp [this]; rw [List.getElem?_eq_getElem this] at h; exact (Option.some.inj h).symm
  · simp [hij]

theorem get_set_self (l : List (Fin 2)) (i : Nat) (w : Fin 2) (h : i < l.length) : (l.set i w)[i]? = some w := by
  simp [List.getElem?_set, h]

theorem cfg_ext {n : Nat} (c : Config n) : c = ⟨c.state, c.head, c.tape⟩ := rfl

/-! ### L2: predecessors exist -/
theorem pred_exists_R {n : Nat} (M : Machine n) (y : Config n) (hy : InV M y) (hr : isRst M y.state.val)
    (h2 : 2 ≤ y.head) (hn : y.head ≤ n + 1) :
    ∃ c, InV M c ∧ step M c = some y ∧ c.head + 1 = y.head := by
  obtain ⟨w, hw⟩ := exists_get y.tape (y.head - 2) (by rw [hy.1]; omega)
  obtain ⟨p, b, hδ⟩ := sig_exists_R M y.state hr w
  have hlt : y.head - 2 < y.tape.length := by rw [hy.1]; omega
  refine ⟨⟨p, y.head - 1, y.tape.set (y.head - 2) b⟩, ⟨by simp [hy.1], Or.inl ⟨by simp; omega, by simp; omega⟩⟩, ?_, by simp; omega⟩
  have := step_of_R M ⟨p, y.head - 1, y.tape.set (y.head - 2) b⟩ b y.state w (by simp; omega)
    (by simp [hy.1]; omega) (by simp only; rw [show y.head - 1 - 1 = y.head - 2 by omega]; exact get_set_self _ _ _ hlt) hδ
  rw [this]; simp only
  rw [show y.head - 1 - 1 = y.head - 2 by omega, show y.head - 1 + 1 = y.head by omega]
  rw [tape_reset _ _ _ _ hw]

theorem pred_exists_L {n : Nat} (M : Machine n) (y : Config n) (hy : InV M y) (hl : isLst M y.state.val)
    (hn : y.head + 1 ≤ n) :
    ∃ c, InV M c ∧ step M c = some y ∧ c.head = y.head + 1 := by
  obtain ⟨w, hw⟩ := exists_get y.tape y.head (by rw [hy.1]; omega)
  obtain ⟨p, b, hδ⟩ := sig_exists_L M y.state hl w
  have hlt : y.head < y.tape.length := by rw [hy.1]; omega
  refine ⟨⟨p, y.head + 1, y.tape.set y.head b⟩, ⟨by simp [hy.1], Or.inl ⟨by simp, by simp; omega⟩⟩, ?_, rfl⟩
  have := step_of_L M ⟨p, y.head + 1, y.tape.set y.head b⟩ b y.state w (by simp)
    (by simp only [Nat.add_sub_cancel]; exact get_set_self _ _ _ hlt) hδ
  rw [this]; simp only [Nat.add_sub_cancel]
  rw [tape_reset _ _ _ _ hw]

/-- Interior configurations of an RC machine always step. -/
theorem interior_steps {n : Nat} (M : Machine n) (hb : Balanced M) (c : Config n)
    (hl : c.tape.length = n) (h1 : 1 ≤ c.head) (hn : c.head ≤ n) : ∃ d, step M c = some d := by
  obtain ⟨b, hbv⟩ := exists_get c.tape (c.head - 1) (by omega)
  have he := bal_entries M hb (2 * c.state.val + b.val) (by have := c.state.isLt; have := b.isLt; omega)
  rw [resR_eq, resL_eq] at he
  simp only [Bool.or_eq_true] at he
  rcases he with h | h
  · rcases hr : rawR (M.δ c.state (.work b)) with _ | r
    · rw [hr] at h; simp at h
    · obtain ⟨q', w, hδ, _⟩ := rawR_some _ r hr
      exact ⟨_, step_of_R M c b q' w (by omega) (by omega) hbv hδ⟩
  · rcases hr : rawL (M.δ c.state (.work b)) with _ | r
    · rw [hr] at h; simp at h
    · obtain ⟨q', w, hδ, _⟩ := rawL_some _ r hr
      exact ⟨_, step_of_L M c b q' w (by omega) hbv hδ⟩

/-! ### L3: uniqueness of interior predecessors -/
theorem pred_unique {n : Nat} (M : Machine n) (hb : Balanced M) (hp : ∀ s, s < n → Pure M s)
    (c c' y : Config n) (hc : InV M c) (hc' : InV M c') (h1 : step M c = some y) (h2 : step M c' = some y)
    (hi : 1 ≤ c.head ∧ c.head ≤ n) (hi' : 1 ≤ c'.head ∧ c'.head ≤ n) : c = c' := by
  obtain ⟨b, hbv⟩ := exists_get c.tape (c.head - 1) (by rw [hc.1]; omega)
  obtain ⟨b', hbv'⟩ := exists_get c'.tape (c'.head - 1) (by rw [hc'.1]; omega)
  have hm := step_moves M c y h1
  have hm' := step_moves M c' y h2
  have hl1 := hc.1; have hl2 := hc'.1
  rcases hm with hR | hL <;> rcases hm' with hR' | hL'
  · obtain ⟨w, hδ⟩ := step_R_full M c y b (by omega) hbv h1 hR
    obtain ⟨w', hδ'⟩ := step_R_full M c' y b' (by omega) hbv' h2 hR'
    have e1 := step_of_R M c b y.state w (by omega) (by omega) hbv hδ
    have e2 := step_of_R M c' b' y.state w' (by omega) (by omega) hbv' hδ'
    rw [h1] at e1; rw [h2] at e2
    replace e1 := Option.some.inj e1; replace e2 := Option.some.inj e2
    have hh : c.head = c'.head := by omega
    have hww : w = w' := by
      have t1 : y.tape = c.tape.set (c.head - 1) w := by rw [e1]
      have t2 : y.tape = c'.tape.set (c'.head - 1) w' := by rw [e2]
      have g1 := get_set_self c.tape (c.head - 1) w (by rw [hc.1]; omega)
      have g2 := get_set_self c'.tape (c'.head - 1) w' (by rw [hc'.1]; omega)
      rw [← t1] at g1; rw [← t2, ← hh] at g2; rw [g1] at g2; exact Option.some.inj g2
    subst hww
    obtain ⟨hs, hbb⟩ := entry_unique_R M hb _ _ _ _ _ _ hδ hδ'
    subst hbb
    have t1 : c.tape = (y.tape).set (c.head - 1) b := by
      rw [e1]; simp only; rw [tape_reset _ _ _ _ hbv]
    have t2 : c'.tape = (y.tape).set (c'.head - 1) b := by
      rw [e2]; simp only; rw [tape_reset _ _ _ _ hbv']
    rw [cfg_ext c, cfg_ext c', hs, hh, t1, t2, hh]
  · have := into_Rst M hp c y b (by omega) hbv h1 hR
    have := into_Lst M hp c' y b' (by omega) hbv' h2 hL'.symm
    exact absurd ⟨‹isRst M y.state.val›, this⟩ (rst_not_lst M _)
  · have := into_Lst M hp c y b (by omega) hbv h1 hL.symm
    have := into_Rst M hp c' y b' (by omega) hbv' h2 hR'
    exact absurd ⟨this, ‹isLst M y.state.val›⟩ (rst_not_lst M _)
  · obtain ⟨w, hδ⟩ := step_L_full M c y b (by omega) hbv h1 hL.symm
    obtain ⟨w', hδ'⟩ := step_L_full M c' y b' (by omega) hbv' h2 hL'.symm
    have e1 := step_of_L M c b y.state w (by omega) hbv hδ
    have e2 := step_of_L M c' b' y.state w' (by omega) hbv' hδ'
    rw [h1] at e1; rw [h2] at e2
    replace e1 := Option.some.inj e1; replace e2 := Option.some.inj e2
    have hh : c.head = c'.head := by omega
    have hww : w = w' := by
      have t1 : y.tape = c.tape.set (c.head - 1) w := by rw [e1]
      have t2 : y.tape = c'.tape.set (c'.head - 1) w' := by rw [e2]
      have g1 := get_set_self c.tape (c.head - 1) w (by rw [hc.1]; omega)
      have g2 := get_set_self c'.tape (c'.head - 1) w' (by rw [hc'.1]; omega)
      rw [← t1] at g1; rw [← t2, ← hh] at g2; rw [g1] at g2; exact Option.some.inj g2
    subst hww
    obtain ⟨hs, hbb⟩ := entry_unique_L M hb _ _ _ _ _ _ hδ hδ'
    subst hbb
    have t1 : c.tape = (y.tape).set (c.head - 1) b := by
      rw [e1]; simp only; rw [tape_reset _ _ _ _ hbv]
    have t2 : c'.tape = (y.tape).set (c'.head - 1) b := by
      rw [e2]; simp only; rw [tape_reset _ _ _ _ hbv']
    rw [cfg_ext c, cfg_ext c', hs, hh, t1, t2, hh]

/-! ### L1.5: an explicit list containing V' (size n (n+1) 2^n) -/
def cellsOf {n : Nat} (M : Machine n) (s : Fin n) : List Nat :=
  List.range' 1 n ++ (if isLst M s.val then [0] else [n + 1])

def allV {n : Nat} (M : Machine n) : List (Config n) :=
  (List.finRange n).flatMap (fun s => (cellsOf M s).flatMap (fun h => (allTapes n).map (fun τ => ⟨s, h, τ⟩)))

theorem allV_len {n : Nat} (M : Machine n) : (allV M).length = n * ((n + 1) * 2 ^ n) := by
  unfold allV
  rw [List.length_flatMap]
  rw [sum_map_congr _ (fun _ => (n + 1) * 2 ^ n)]
  · rw [sum_map_const, List.length_finRange]
  · intro s _
    rw [List.length_flatMap, sum_map_congr _ (fun _ => 2 ^ n)]
    · rw [sum_map_const]; unfold cellsOf; split <;> simp
    · intro h _; simp [allTapes_len]

theorem mem_allV {n : Nat} (M : Machine n) (c : Config n) (hc : InV M c) : c ∈ allV M := by
  unfold allV
  simp only [List.mem_flatMap, List.mem_map]
  refine ⟨c.state, List.mem_finRange _, c.head, ?_, c.tape, mem_allTapes' n _ hc.1, rfl⟩
  unfold cellsOf
  rcases hc.2 with h | ⟨h0, hl⟩ | ⟨h1, hr⟩
  · simp [List.mem_range']; left; exact ⟨c.head - 1, by omega, by omega⟩
  · simp [hl, h0]
  · have : ¬ isLst M c.state.val := fun h => rst_not_lst M _ ⟨hr, h⟩
    simp [this, h1]

end Stab
/-! T4 — runs, unvisited configurations, the counting frame. -/
namespace Stab
open DLBAParity DP017

structure IsRun {n : Nat} (M : Machine n) (cfg : Nat → Config n) (t : Nat) : Prop where
  step_ok : ∀ i, i < t → step M (cfg i) = some (cfg (i + 1))
  halt : step M (cfg t) = none
  inV : ∀ i, i ≤ t → InV M (cfg i)
  norep : ∀ i j, i < j → j ≤ t → cfg i ≠ cfg j

theorem isRun_of {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (c0 : Config n) (t : Nat)
    (hv0 : InV M c0) (hh : HaltsAt M c0 t) : IsRun M (cfgOf M c0) t := by
  obtain ⟨h0, hstep, hstop, _, hnorep⟩ := run_facts M c0 n ⟨hv0.1, by rcases hv0.2 with h | h | h <;> omega⟩ t hh
  refine ⟨hstep, hstop, ?_, hnorep⟩
  intro i; induction i with
  | zero => intro _; rw [h0]; exact hv0
  | succ i ih => intro hi; exact step_closed M hp _ _ (ih (by omega)) (hstep i (by omega))

theorem run_succ' {n : Nat} (M : Machine n) (c x : Config n) (d : Nat) (hs : step M c = some x) :
    run M (d + 1) c = run M d x := by simp [run, hs]

theorem run_reach {n : Nat} (M : Machine n) (cfg : Nat → Config n) (t : Nat) (hr : IsRun M cfg t) :
    ∀ k i, i + k = t → run M k (cfg i) = some (cfg t) := by
  intro k; induction k with
  | zero => intro i h; simp [run]; rw [← h]; rfl
  | succ k ih => intro i h; rw [run_succ' M _ _ _ (hr.step_ok i (by omega))]; exact ih (i + 1) (by omega)

theorem run_det {n : Nat} (M : Machine n) (x z z' : Config n) (a b : Nat)
    (h1 : run M a x = some z) (s1 : step M z = none) (h2 : run M b x = some z') (s2 : step M z' = none) :
    a = b ∧ z = z' := by
  have := haltsAt_unique M x a b ⟨z, h1, s1⟩ ⟨z', h2, s2⟩
  subst this; rw [h1] at h2; exact ⟨rfl, Option.some.inj h2⟩

/-- Configurations flowing into a sink other than the halting one are unvisited. -/
theorem unvis_of_sink {n : Nat} (M : Machine n) (cfg : Nat → Config n) (t : Nat) (hr : IsRun M cfg t)
    (x z : Config n) (d : Nat) (h : run M d x = some z) (hz : step M z = none) (hne : z ≠ cfg t) :
    ∀ i, i ≤ t → cfg i ≠ x := by
  intro i hi e
  have h2 := run_reach M cfg t hr (t - i) i (by omega)
  rw [e] at h2
  exact hne (run_det M x z (cfg t) d (t - i) h hz h2 hr.halt).2

theorem len_filter_split {α : Type} (p : α → Bool) : ∀ (l : List α),
    l.length = (l.filter p).length + (l.filter (fun x => !p x)).length
  | [] => rfl
  | a :: l => by
    have := len_filter_split p l
    cases h : p a <;> simp [List.filter, h] <;> omega

/-- The frame: unvisited configurations of `V'` add to the run. -/
theorem frame {n : Nat} (M : Machine n) (cfg : Nat → Config n) (t : Nat) (hr : IsRun M cfg t)
    (U W : List (Config n)) (hU : U.Nodup) (hin : ∀ x ∈ U, InV M x)
    (hW : ∀ x ∈ U, ∀ i, i ≤ t → cfg i = x → x ∈ W) :
    t + 1 + U.length ≤ n * ((n + 1) * 2 ^ n) + W.length := by
  classical
  let vis : Config n → Bool := fun x => decide (∃ i, i ≤ t ∧ cfg i = x)
  have hsplit := len_filter_split vis U
  have hU1 : (U.filter vis).length ≤ W.length := by
    apply nodup_len_le _ _ (List.Sublist.nodup List.filter_sublist hU)
    intro x hx
    rw [List.mem_filter] at hx
    obtain ⟨hxU, hv⟩ := hx
    simp only [vis, decide_eq_true_eq] at hv
    obtain ⟨i, hi, e⟩ := hv
    exact hW x hxU i hi e
  let R := (List.range (t + 1)).map cfg
  have hR : R.Nodup := by
    apply nodup_map_on _ _ List.nodup_range
    intro i hi j hj e
    simp only [List.mem_range] at hi hj
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd e (hr.norep i j h (by omega))
    · exact h
    · exact absurd e.symm (hr.norep j i h (by omega))
  have hRU : (R ++ U.filter (fun x => !vis x)).Nodup := by
    rw [List.nodup_append]
    refine ⟨hR, List.Sublist.nodup List.filter_sublist hU, ?_⟩
    intro a ha b hb e
    subst e
    simp only [R, List.mem_map, List.mem_range] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    rw [List.mem_filter] at hb
    simp only [vis, Bool.not_eq_true', decide_eq_false_iff_not] at hb
    exact hb.2 ⟨i, by omega, rfl⟩
  have hsub := nodup_len_le _ (allV M) hRU (by
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [R, List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact mem_allV M _ (hr.inV i (by omega))
    · exact mem_allV M _ (hin x (List.mem_filter.1 hx).1))
  rw [List.length_append, allV_len] at hsub
  have : R.length = t + 1 := by simp [R]
  omega

/-! ### distances to a sink -/
theorem dist_down {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (z : Config n) :
    ∀ D x, InV M x → run M D x = some z → ∀ d, d ≤ D → ∃ y, InV M y ∧ run M d y = some z := by
  intro D; induction D with
  | zero => intro x hx h d hd; exact ⟨x, hx, by rw [show d = 0 by omega]; exact h⟩
  | succ D ih =>
    intro x hx h d hd
    rcases Nat.lt_or_ge d (D + 1) with hl | hl
    · cases hs : step M x with
      | none => simp [run, hs] at h
      | some x' =>
        rw [run_succ' M _ _ _ hs] at h
        exact ih x' (step_closed M hp _ _ hx hs) h d (by omega)
    · exact ⟨x, hx, by rw [show d = D + 1 by omega]; exact h⟩

/-- **Sink-family count.** Every sink `z ∈ Zs` (≠ the halting configuration) with a configuration of
`V'` at distance `D z` contributes `D z + 1` unvisited configurations. -/
theorem sink_count {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (cfg : Nat → Config n) (t : Nat)
    (hr : IsRun M cfg t) (Zs : List (Config n)) (D : Config n → Nat) (hZ : Zs.Nodup)
    (hz : ∀ z ∈ Zs, step M z = none ∧ z ≠ cfg t)
    (hD : ∀ z ∈ Zs, ∃ x, InV M x ∧ run M (D z) x = some z)
    (U2 W : List (Config n)) (hU2 : U2.Nodup) (hin2 : ∀ x ∈ U2, InV M x)
    (hW : ∀ x ∈ U2, ∀ i, i ≤ t → cfg i = x → x ∈ W)
    (hdisj : ∀ x ∈ U2, ∀ z ∈ Zs, ∀ d, d ≤ D z → run M d x ≠ some z) :
    t + 1 + (Zs.map (fun z => D z + 1)).sum + U2.length ≤ n * ((n + 1) * 2 ^ n) + W.length := by
  classical
  let ch : Config n → Nat → Config n := fun z d =>
    if h : ∃ x, InV M x ∧ run M d x = some z then Classical.choose h else z
  have hch : ∀ z ∈ Zs, ∀ d, d ≤ D z → InV M (ch z d) ∧ run M d (ch z d) = some z := by
    intro z hzm d hd
    obtain ⟨x, hx, hrx⟩ := hD z hzm
    have hex := dist_down M hp z (D z) x hx hrx d hd
    simp only [ch, dif_pos hex]
    exact Classical.choose_spec hex
  let U1 := Zs.flatMap (fun z => (List.range (D z + 1)).map (ch z))
  have hU1len : U1.length = (Zs.map (fun z => D z + 1)).sum := by
    simp only [U1, List.length_flatMap, List.length_map, List.length_range]
  have hmem : ∀ x ∈ U1, ∃ z ∈ Zs, ∃ d, d ≤ D z ∧ x = ch z d := by
    intro x hx
    simp only [U1, List.mem_flatMap, List.mem_map, List.mem_range] at hx
    obtain ⟨z, hz, d, hd, rfl⟩ := hx
    exact ⟨z, hz, d, by omega, rfl⟩
  have hU1 : U1.Nodup := by
    unfold List.Nodup
    rw [List.pairwise_flatMap]
    constructor
    · intro z hzm
      apply nodup_map_on _ _ List.nodup_range
      intro d hd d' hd' e
      simp only [List.mem_range] at hd hd'
      have h1 := hch z hzm d (by omega)
      have h2 := hch z hzm d' (by omega)
      rw [e] at h1
      exact (run_det M _ _ _ _ _ h1.2 (hz z hzm).1 h2.2 (hz z hzm).1).1
    · apply List.Pairwise.imp_of_mem _ hZ
      intro z z' hzm hzm' hne x hx y hy e
      simp only [List.mem_map, List.mem_range] at hx hy
      obtain ⟨d, hd, rfl⟩ := hx
      obtain ⟨d', hd', rfl⟩ := hy
      have h1 := hch z hzm d (by omega)
      have h2 := hch z' hzm' d' (by omega)
      rw [e] at h1
      exact hne (run_det M _ _ _ _ _ h1.2 (hz z hzm).1 h2.2 (hz z' hzm').1).2
  have hall : (U1 ++ U2).Nodup := by
    rw [List.nodup_append]
    refine ⟨hU1, hU2, ?_⟩
    intro a ha b hb e
    subst e
    obtain ⟨z, hzm, d, hd, rfl⟩ := hmem a ha
    exact hdisj _ hb z hzm d hd (hch z hzm d hd).2
  have := frame M cfg t hr (U1 ++ U2) W hall
    (by
      intro x hx; rw [List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨z, hzm, d, hd, rfl⟩ := hmem x hx; exact (hch z hzm d hd).1
      · exact hin2 x hx)
    (by
      intro x hx i hi e
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨z, hzm, d, hd, rfl⟩ := hmem x hx
        exact absurd e (unvis_of_sink M cfg t hr _ z d (hch z hzm d hd).2 (hz z hzm).1 (hz z hzm).2 i hi)
      · exact hW x hx i hi e)
  rw [List.length_append, hU1len] at this
  omega

end Stab
/-! T4 — sink helpers and Case 1 (a second sink state). -/
namespace Stab
open DLBAParity DP017

theorem sink_marker {n : Nat} (M : Machine n) (hb : Balanced M) (z : Config n) (hz : InV M z)
    (hs : step M z = none) : z.head = 0 ∨ z.head = n + 1 := by
  rcases hz.2 with h | h | h
  · obtain ⟨d, hd⟩ := interior_steps M hb z hz.1 h.1 h.2; rw [hs] at hd; cases hd
  · left; exact h.1
  · right; exact h.1

theorem sink_same {n : Nat} (M : Machine n) (z : Config n) (hz : InV M z) (hs : step M z = none)
    (hm : z.head = 0 ∨ z.head = n + 1) (τ : List (Fin 2)) (hτ : τ.length = n) :
    step M ⟨z.state, z.head, τ⟩ = none :=
  marker_halt M z _ hs rfl rfl (by simp [hτ, hz.1]) (by rw [hz.1]; exact hm)

theorem run_one {n : Nat} (M : Machine n) (x z : Config n) (h : step M x = some z) : run M 1 x = some z := by
  rw [run_succ' M _ _ _ h]; rfl

theorem sink_pred {n : Nat} (M : Machine n) (hn : 1 ≤ n) (z : Config n) (hz : InV M z)
    (hm : z.head = 0 ∨ z.head = n + 1) :
    ∃ x, InV M x ∧ step M x = some z ∧ (z.head = 0 → x.head = 1) ∧ (z.head = n + 1 → x.head = n) := by
  rcases hm with h | h
  · have hl : isLst M z.state.val := by
      rcases hz.2 with h' | h' | h'
      · omega
      · exact h'.2
      · omega
    obtain ⟨x, hx, hs, hh⟩ := pred_exists_L M z hz hl (by omega)
    exact ⟨x, hx, hs, fun _ => by omega, fun _ => by omega⟩
  · have hr : isRst M z.state.val := by
      rcases hz.2 with h' | h' | h'
      · omega
      · omega
      · exact h'.2
    obtain ⟨x, hx, hs, hh⟩ := pred_exists_R M z hz hr (by omega) (by omega)
    exact ⟨x, hx, hs, fun _ => by omega, fun _ => by omega⟩

theorem len_filter_sum {α : Type} (p : α → Bool) : ∀ (l : List α),
    (l.filter p).length = (l.map (fun x => if p x then 1 else 0)).sum
  | [] => rfl
  | a :: l => by
    have := len_filter_sum p l
    cases h : p a <;> simp [List.filter, h] <;> omega

theorem len_filter_ne (n : Nat) (e : List (Fin 2)) (he : e.length = n) :
    ((allTapes n).filter (fun τ => decide (τ ≠ e))).length + 1 = 2 ^ n := by
  subst he
  rw [len_filter_sum, ← sum_gc e]
  congr 1
  apply sum_map_congr; intro x _; simp only [gc]; by_cases h : x = e <;> simp [h]

def sinkList {n : Nat} (X : Fin n) (h : Nat) (e : List (Fin 2)) : List (Config n) :=
  ((allTapes n).filter (fun τ => decide (τ ≠ e))).map (fun τ => ⟨X, h, τ⟩)

def blockList {n : Nat} (X : Fin n) (h : Nat) : List (Config n) :=
  (allTapes n).map (fun τ => ⟨X, h, τ⟩)

theorem sinkList_nodup {n : Nat} (X : Fin n) (h : Nat) (e : List (Fin 2)) : (sinkList X h e).Nodup :=
  nodup_map_on _ _ (List.Sublist.nodup List.filter_sublist (allTapes_nodup n))
    (by intro x _ y _ hxy; simpa using hxy)

theorem blockList_nodup {n : Nat} (X : Fin n) (h : Nat) : (blockList X h).Nodup :=
  nodup_map_on _ _ (allTapes_nodup n) (by intro x _ y _ hxy; simpa using hxy)

theorem mem_sinkList {n : Nat} (X : Fin n) (h : Nat) (e : List (Fin 2)) (c : Config n) :
    c ∈ sinkList X h e ↔ ∃ τ, τ.length = n ∧ τ ≠ e ∧ c = ⟨X, h, τ⟩ := by
  simp only [sinkList, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨τ, ⟨hτ, hne⟩, rfl⟩
    exact ⟨τ, len_of_mem_allTapes n τ hτ, hne, rfl⟩
  · rintro ⟨τ, hl, hne, rfl⟩; exact ⟨τ, ⟨mem_allTapes' n τ hl, hne⟩, rfl⟩

theorem mem_blockList {n : Nat} (X : Fin n) (h : Nat) (c : Config n) :
    c ∈ blockList X h ↔ ∃ τ, τ.length = n ∧ c = ⟨X, h, τ⟩ := by
  simp only [blockList, List.mem_map]
  constructor
  · rintro ⟨τ, hτ, rfl⟩; exact ⟨τ, len_of_mem_allTapes n τ hτ, rfl⟩
  · rintro ⟨τ, hl, rfl⟩; exact ⟨τ, mem_allTapes' n τ hl, rfl⟩

theorem blockList_len {n : Nat} (X : Fin n) (h : Nat) : (blockList X h).length = 2 ^ n := by
  simp [blockList, allTapes_len]

theorem sinkList_len {n : Nat} (X : Fin n) (h : Nat) (e : List (Fin 2)) (he : e.length = n) :
    (sinkList X h e).length + 1 = 2 ^ n := by
  simp only [sinkList, List.length_map]; exact len_filter_ne n e he

/-- Facts about the halting sinks `(X, 0, τ)`, `τ ≠ e`. -/
theorem left_sinks {n : Nat} (M : Machine n) (hb : Balanced M) (cfg : Nat → Config n) (t : Nat)
    (hr : IsRun M cfg t) (h0 : (cfg t).head = 0) :
    ∀ z ∈ sinkList (cfg t).state 0 (cfg t).tape, step M z = none ∧ z ≠ cfg t ∧ InV M z := by
  intro z hz
  rw [mem_sinkList] at hz
  obtain ⟨τ, hl, hne, rfl⟩ := hz
  have hv := hr.inV t (Nat.le_refl _)
  refine ⟨?_, fun e => hne (by rw [← e]), ⟨hl, ?_⟩⟩
  · have := sink_same M (cfg t) hv hr.halt (Or.inl h0) τ hl
    rw [h0] at this; exact this
  · have := hv.2; rw [h0] at this; exact this

/-- **Case 1**: a sink in `V'` other than the `(X, 0, ·)`. -/
theorem case1 {n : Nat} (M : Machine n) (hn : 3 ≤ n) (hb : Balanced M) (hp : ∀ s, s < n → Pure M s)
    (cfg : Nat → Config n) (t : Nat) (hr : IsRun M cfg t) (h0 : (cfg t).head = 0)
    (z : Config n) (hz : InV M z) (hzs : step M z = none)
    (hne : ¬ (z.state = (cfg t).state ∧ z.head = 0)) :
    t + 4 * 2 ^ n ≤ n * ((n + 1) * 2 ^ n) + 1 := by
  have hm := sink_marker M hb z hz hzs
  let A := sinkList (cfg t).state 0 (cfg t).tape
  let B := blockList z.state z.head
  have hA := left_sinks M hb cfg t hr h0
  have hB : ∀ y ∈ B, step M y = none ∧ y ≠ cfg t ∧ InV M y := by
    intro y hy
    rw [mem_blockList] at hy
    obtain ⟨τ, hl, rfl⟩ := hy
    refine ⟨sink_same M z hz hzs hm τ hl, fun e => hne ?_, ⟨hl, hz.2⟩⟩
    have e1 := congrArg Config.state e; have e2 := congrArg Config.head e
    simp at e1 e2; exact ⟨e1, by omega⟩
  have hZ : (A ++ B).Nodup := by
    rw [List.nodup_append]
    refine ⟨sinkList_nodup _ _ _, blockList_nodup _ _, ?_⟩
    intro a ha b hb' e
    subst e
    rw [mem_sinkList] at ha; rw [mem_blockList] at hb'
    obtain ⟨τ, _, _, rfl⟩ := ha
    obtain ⟨τ', _, e⟩ := hb'
    simp at e
    exact hne ⟨e.1.symm, e.2.1.symm⟩
  have hall : ∀ y ∈ A ++ B, step M y = none ∧ y ≠ cfg t ∧ InV M y := by
    intro y hy; rw [List.mem_append] at hy
    rcases hy with hy | hy
    · exact hA y hy
    · exact hB y hy
  have := sink_count M hp cfg t hr (A ++ B) (fun _ => 1) hZ
    (fun y hy => ⟨(hall y hy).1, (hall y hy).2.1⟩)
    (by
      intro y hy
      have hy' := hall y hy
      obtain ⟨x, hx, hs, _⟩ := sink_pred M (by omega) y hy'.2.2 (sink_marker M hb y hy'.2.2 hy'.1)
      exact ⟨x, hx, run_one M x y hs⟩)
    [] [] (by simp) (by simp) (by simp) (by simp)
  rw [sum_map_const, List.length_append] at this
  have h1 : A.length + 1 = 2 ^ n := sinkList_len (cfg t).state 0 (cfg t).tape (hr.inV t (Nat.le_refl _)).1
  have h2 : B.length = 2 ^ n := blockList_len z.state z.head
  simp only [List.length_nil] at this
  have : 2 ≤ 2 ^ n := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ n))
  omega

end Stab
/-! T4 — Case 2a: an L-state `S'` fed by no right-marker entry. -/
namespace Stab
open DLBAParity DP017

theorem step_rend {n : Nat} (M : Machine n) (c d : Config n) (hl : c.tape.length = n) (hh : c.head = n + 1)
    (hs : step M c = some d) : M.δ c.state .rend = some (d.state, .rend, .L) ∧ d.head = n ∧ d.tape = c.tape := by
  have rc : DLBAParity.read c = .rend := by simp [DLBAParity.read, hh, hl]
  unfold step at hs
  rw [rc] at hs
  rcases hδ : M.δ c.state .rend with _ | ⟨q', s, dir⟩
  · rw [hδ] at hs; simp at hs
  · rw [hδ] at hs
    cases s <;> cases dir <;> simp [hh, hl] at hs
    all_goals (first | omega | (subst hs; simp))

theorem run_one_inv {n : Nat} (M : Machine n) (x z : Config n) (h : run M 1 x = some z) : step M x = some z := by
  simp only [run] at h
  cases hs : step M x with
  | none => rw [hs] at h; simp at h
  | some y => rw [hs] at h; simp [run] at h; rw [h]

/-- No configuration of `V'` steps into `(S', n, τ)`. -/
theorem no_pred_2a {n : Nat} (M : Machine n) (hn : 2 ≤ n) (hp : ∀ s, s < n → Pure M s) (S' : Fin n) (hS : isLst M S'.val)
    (hnf : ∀ p : Fin n, isRst M p.val → M.δ p .rend ≠ some (S', .rend, .L))
    (x c : Config n) (hxs : x.state = S') (hxh : x.head = n) (hc : InV M c) (hs : step M c = some x) : False := by
  rcases step_moves M c x hs with h | h
  · obtain ⟨b, hbv⟩ := exists_get c.tape (c.head - 1) (by rw [hc.1]; omega)
    have hn1 : 1 ≤ c.head := by
      rcases hc.2 with h' | h' | h'
      · exact h'.1
      · have := c.state.isLt; omega
      · omega
    have := into_Rst M hp c x b (by omega) hbv hs h
    rw [hxs] at this
    exact rst_not_lst M _ ⟨this, hS⟩
  · have hh : c.head = n + 1 := by omega
    have hr : isRst M c.state.val := by
      rcases hc.2 with h' | h' | h'
      · omega
      · omega
      · exact h'.2
    obtain ⟨hδ, _, _⟩ := step_rend M c x hc.1 hh hs
    rw [hxs] at hδ
    exact hnf c.state hr hδ

theorem case2a {n : Nat} (M : Machine n) (hn : 3 ≤ n) (hb : Balanced M) (hp : ∀ s, s < n → Pure M s)
    (cfg : Nat → Config n) (t : Nat) (hr : IsRun M cfg t) (h0 : (cfg t).head = 0)
    (S' : Fin n) (hS : isLst M S'.val)
    (hnf : ∀ p : Fin n, isRst M p.val → M.δ p .rend ≠ some (S', .rend, .L)) :
    t + 4 * 2 ^ n ≤ n * ((n + 1) * 2 ^ n) + 3 := by
  let A := sinkList (cfg t).state 0 (cfg t).tape
  have hA := left_sinks M hb cfg t hr h0
  let nxt : Config n → Config n := fun x => (step M x).getD x
  let S1 := blockList S' n
  let S2 := S1.map nxt
  have hS1 : ∀ x ∈ S1, x.state = S' ∧ x.head = n ∧ InV M x ∧ step M x = some (nxt x) := by
    intro x hx
    rw [mem_blockList] at hx
    obtain ⟨τ, hl, rfl⟩ := hx
    have hv : InV M ⟨S', n, τ⟩ := ⟨hl, Or.inl ⟨show 1 ≤ n by omega, Nat.le_refl n⟩⟩
    obtain ⟨d, hd⟩ := interior_steps M hb ⟨S', n, τ⟩ hl (show 1 ≤ n by omega) (Nat.le_refl n)
    exact ⟨rfl, rfl, hv, by simp [nxt, hd]⟩
  have hS2 : ∀ y ∈ S2, ∃ x ∈ S1, step M x = some y ∧ InV M y ∧ (y.head + 1 = n ∨ y.head = n + 1) := by
    intro y hy
    simp only [S2, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨_, hxh, hxv, hxs⟩ := hS1 x hx
    refine ⟨x, hx, hxs, step_closed M hp _ _ hxv hxs, ?_⟩
    rcases step_moves M _ _ hxs with h | h <;> omega
  -- visits of S1: only at time 0
  have hv1 : ∀ x ∈ S1, ∀ i, i ≤ t → cfg i = x → i = 0 := by
    intro x hx i hi e
    obtain ⟨hxs, hxh, _, _⟩ := hS1 x hx
    rcases Nat.eq_zero_or_pos i with h | h
    · exact h
    · exfalso
      have := hr.step_ok (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega, e] at this
      exact no_pred_2a M (by omega) hp S' hS hnf x _ hxs hxh (hr.inV (i - 1) (by omega)) this
  let U2 := S1 ++ S2
  let W := [cfg 0, cfg 1]
  have hU2n : U2.Nodup := by
    rw [List.nodup_append]
    refine ⟨blockList_nodup _ _, ?_, ?_⟩
    · apply nodup_map_on _ _ (blockList_nodup _ _)
      intro x hx x' hx' e
      obtain ⟨_, hxh, hxv, hxs⟩ := hS1 x hx
      obtain ⟨_, hxh', hxv', hxs'⟩ := hS1 x' hx'
      rw [← e] at hxs'
      exact pred_unique M hb hp x x' _ hxv hxv' hxs hxs' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · intro a ha b hb' e
      subst e
      obtain ⟨_, hah, _, _⟩ := hS1 a ha
      obtain ⟨_, _, _, _, h⟩ := hS2 a hb'
      omega
  have hin2 : ∀ x ∈ U2, InV M x := by
    intro x hx; rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact (hS1 x hx).2.2.1
    · obtain ⟨_, _, _, h, _⟩ := hS2 x hx; exact h
  have hW : ∀ x ∈ U2, ∀ i, i ≤ t → cfg i = x → x ∈ W := by
    intro x hx i hi e
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · have := hv1 x hx i hi e; subst this; simp [W, e]
    · obtain ⟨x1, hx1, hs1, hyv, hyh⟩ := hS2 x hx
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; simp [W, e]
      · have hst := hr.step_ok (i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega, e] at hst
        have hcv := hr.inV (i - 1) (by omega)
        obtain ⟨_, hx1h, hx1v, _⟩ := hS1 x1 hx1
        -- the predecessor cfg (i-1) is interior
        have hint : 1 ≤ (cfg (i - 1)).head ∧ (cfg (i - 1)).head ≤ n := by
          rcases step_moves M _ _ hst with hm | hm
          · rcases hcv.2 with h' | h' | h'
            · exact h'
            · omega
            · omega
          · rcases hcv.2 with h' | h' | h'
            · exact h'
            · omega
            · omega
        have := pred_unique M hb hp _ _ _ hcv hx1v hst hs1 hint ⟨by omega, by omega⟩
        have h1 := hv1 x1 hx1 (i - 1) (by omega) this
        have : i = 1 := by omega
        subst this; simp [W, e]
  have hdisj : ∀ x ∈ U2, ∀ z ∈ A, ∀ d, d ≤ 1 → run M d x ≠ some z := by
    intro x hx z hz d hd hrun
    have hxh : x.head + 1 = n ∨ x.head = n ∨ x.head = n + 1 := by
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · right; left; exact (hS1 x hx).2.1
      · obtain ⟨_, _, _, _, h⟩ := hS2 x hx; omega
    rw [mem_sinkList] at hz
    obtain ⟨τ, _, _, rfl⟩ := hz
    rcases (by omega : d = 0 ∨ d = 1) with h | h
    · subst h; simp [run] at hrun; subst hrun; simp at hxh; omega
    · subst h
      have := step_moves M _ _ (run_one_inv M _ _ hrun)
      simp at this; omega
  have := sink_count M hp cfg t hr A (fun _ => 1) (sinkList_nodup _ _ _)
    (fun y hy => ⟨(hA y hy).1, (hA y hy).2.1⟩)
    (by
      intro y hy
      have hy' := hA y hy
      obtain ⟨x, hx, hs, _⟩ := sink_pred M (by omega) y hy'.2.2 (sink_marker M hb y hy'.2.2 hy'.1)
      exact ⟨x, hx, run_one M x y hs⟩)
    U2 W hU2n hin2 hW hdisj
  rw [sum_map_const] at this
  have h1 : A.length + 1 = 2 ^ n := sinkList_len (cfg t).state 0 (cfg t).tape (hr.inV t (Nat.le_refl _)).1
  have h2 : U2.length = 2 ^ n + 2 ^ n := by
    simp [U2, S2, S1, blockList_len]
  have h3 : W.length = 2 := rfl
  omega

end Stab
/-! T4 — Lemma 2 tools: splicing a tape suffix, marker steps, walks. -/
namespace Stab
open DLBAParity DP017

def splice (l τ : List (Fin 2)) (k : Nat) : List (Fin 2) := l.take k ++ τ.drop k

theorem splice_len (l τ : List (Fin 2)) (k : Nat) (h : τ.length = l.length) (hk : k ≤ l.length) :
    (splice l τ k).length = l.length := by
  simp [splice, List.length_take, List.length_drop]; omega

theorem splice_get_lt (l τ : List (Fin 2)) (k i : Nat) (hi : i < k) (hk : k ≤ l.length) :
    (splice l τ k)[i]? = l[i]? := by
  unfold splice
  rw [List.getElem?_append_left (by simp; omega)]
  simp [List.getElem?_take, hi]

theorem splice_set (l τ : List (Fin 2)) (k i : Nat) (w : Fin 2) (hi : i < k) (hk : k ≤ l.length) :
    (splice l τ k).set i w = splice (l.set i w) τ k := by
  unfold splice
  rw [List.set_append_left _ _ (by simp; omega)]
  congr 1
  apply List.ext_getElem?; intro j
  simp only [List.getElem?_set, List.getElem?_take, List.length_take]
  have hm : min k l.length = k := by omega
  rw [hm]
  by_cases hij : i = j <;> by_cases hjk : j < k <;> simp [hij, hjk]
  all_goals (try omega)
  all_goals (subst hij; simp [hjk, show i < l.length by omega])

theorem step_lend {n : Nat} (M : Machine n) (c d : Config n) (hh : c.head = 0)
    (hs : step M c = some d) : M.δ c.state .lend = some (d.state, .lend, .R) ∧ d.head = 1 ∧ d.tape = c.tape := by
  have rc : DLBAParity.read c = .lend := by simp [DLBAParity.read, hh]
  unfold step at hs
  rw [rc] at hs
  rcases hδ : M.δ c.state .lend with _ | ⟨q', s, dir⟩
  · rw [hδ] at hs; simp at hs
  · rw [hδ] at hs
    cases s <;> cases dir <;> simp [hh] at hs
    all_goals (first | omega | (obtain ⟨_, hs⟩ := hs; subst hs; simp) | (subst hs; simp))

theorem step_of_lend {n : Nat} (M : Machine n) (c : Config n) (q' : Fin n) (hh : c.head = 0)
    (hδ : M.δ c.state .lend = some (q', .lend, .R)) : step M c = some ⟨q', 1, c.tape⟩ := by
  have rc : DLBAParity.read c = .lend := by simp [DLBAParity.read, hh]
  unfold step; rw [rc, hδ]; simp [hh]

theorem step_of_rend {n : Nat} (M : Machine n) (c : Config n) (q' : Fin n) (hh : c.head = c.tape.length + 1)
    (hδ : M.δ c.state .rend = some (q', .rend, .L)) : step M c = some ⟨q', c.tape.length, c.tape⟩ := by
  have rc : DLBAParity.read c = .rend := by simp [DLBAParity.read, hh]
  unfold step; rw [rc, hδ]; simp [hh]

/-- Steps with the head left of cell `k + 1` ignore the tape from cell `k + 1` on. -/
theorem step_splice {n : Nat} (M : Machine n) (c d : Config n) (τ : List (Fin 2)) (k : Nat)
    (hk : c.head ≤ k) (hkl : k ≤ c.tape.length) (hs : step M c = some d) :
    step M ⟨c.state, c.head, splice c.tape τ k⟩ = some ⟨d.state, d.head, splice d.tape τ k⟩ := by
  by_cases h0 : c.head = 0
  · obtain ⟨hδ, hd1, hdt⟩ := step_lend M c d h0 hs
    rw [step_of_lend M ⟨c.state, c.head, splice c.tape τ k⟩ d.state h0 hδ, hd1, hdt]
  · obtain ⟨b, hbv⟩ := exists_get c.tape (c.head - 1) (by omega)
    have hbv' : (splice c.tape τ k)[c.head - 1]? = some b := by
      rw [splice_get_lt _ _ _ _ (by omega) hkl]; exact hbv
    rcases step_moves M c d hs with hR | hL
    · obtain ⟨w, hδ⟩ := step_R_full M c d b h0 hbv hs hR
      have e1 := step_of_R M c b d.state w h0 (by omega) hbv hδ
      rw [hs] at e1; replace e1 := Option.some.inj e1
      have hlen : c.head ≤ (splice c.tape τ k).length := by
        simp [splice, List.length_take]; omega
      rw [step_of_R M ⟨c.state, c.head, splice c.tape τ k⟩ b d.state w h0 hlen hbv' hδ]
      rw [e1]; simp only
      rw [splice_set _ _ _ _ _ (by omega) hkl]
    · obtain ⟨w, hδ⟩ := step_L_full M c d b h0 hbv hs hL.symm
      have e1 := step_of_L M c b d.state w h0 hbv hδ
      rw [hs] at e1; replace e1 := Option.some.inj e1
      rw [step_of_L M ⟨c.state, c.head, splice c.tape τ k⟩ b d.state w h0 hbv' hδ]
      rw [e1]; simp only
      rw [splice_set _ _ _ _ _ (by omega) hkl]

/-- The last time a property holds before it fails at `t`. -/
theorem exists_last (P : Nat → Prop) : ∀ t i0, i0 ≤ t → P i0 → ¬ P t →
    ∃ j, j < t ∧ P j ∧ ∀ i, j < i → i ≤ t → ¬ P i := by
  intro t; induction t with
  | zero => intro i0 h hp hn; rw [show i0 = 0 by omega] at hp; exact absurd hp hn
  | succ t ih =>
    intro i0 h hp hn
    by_cases ht : P t
    · exact ⟨t, by omega, ht, fun i h1 h2 => by rw [show i = t + 1 by omega]; exact hn⟩
    · have hi0 : i0 ≤ t := by
        rcases Nat.lt_or_ge i0 (t + 1) with h' | h'
        · omega
        · rw [show i0 = t + 1 by omega] at hp; exact absurd hp hn
      obtain ⟨j, hj, hpj, hall⟩ := ih i0 hi0 hp ht
      refine ⟨j, by omega, hpj, fun i h1 h2 => ?_⟩
      rcases Nat.lt_or_ge i (t + 1) with h' | h'
      · exact hall i h1 (by omega)
      · rw [show i = t + 1 by omega]; exact hn

theorem head_walk {n : Nat} (M : Machine n) (cfg : Nat → Config n) (t : Nat) (hr : IsRun M cfg t) :
    ∀ k i, i + k = t → (cfg i).head ≤ (cfg t).head + k := by
  intro k; induction k with
  | zero => intro i h; rw [show i = t by omega]; omega
  | succ k ih =>
    intro i h
    have := ih (i + 1) (by omega)
    have := step_moves M _ _ (hr.step_ok i (by omega))
    omega

end Stab
/-! T4 — Lemma 2 (mimic) and Case 2b: every L-state is fed by a right-marker entry. -/
namespace Stab
open DLBAParity DP017

def Fed {n : Nat} (M : Machine n) : Prop :=
  ∀ s : Fin n, isLst M s.val → ∃ p : Fin n, isRst M p.val ∧ M.δ p .rend = some (s, .rend, .L)

theorem has_pred {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (hfed : Fed M)
    (y : Config n) (hy : InV M y) (h2 : 2 ≤ y.head) :
    ∃ c, InV M c ∧ step M c = some y ∧ y.head ≤ c.head + 1 := by
  have hn : y.head ≤ n + 1 := by rcases hy.2 with h | h | h <;> omega
  rcases pure_cases M hp y.state with hr | hl
  · obtain ⟨c, hc, hs, hh⟩ := pred_exists_R M y hy hr h2 hn
    exact ⟨c, hc, hs, by omega⟩
  · by_cases hlt : y.head + 1 ≤ n
    · obtain ⟨c, hc, hs, hh⟩ := pred_exists_L M y hy hl hlt
      exact ⟨c, hc, hs, by omega⟩
    · have hyn : y.head = n := by
        rcases hy.2 with h | h | h
        · omega
        · omega
        · exact absurd ⟨h.2, hl⟩ (rst_not_lst M _)
      obtain ⟨p, hpr, hδ⟩ := hfed y.state hl
      refine ⟨⟨p, n + 1, y.tape⟩, ⟨hy.1, Or.inr (Or.inr ⟨rfl, hpr⟩)⟩, ?_, by simp; omega⟩
      rw [step_of_rend M ⟨p, n + 1, y.tape⟩ y.state (by simp [hy.1]) hδ]
      simp only [hy.1]; congr 1
      show _ = (⟨y.state, y.head, y.tape⟩ : Config n); rw [hyn]

theorem back_chain {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (hfed : Fed M) :
    ∀ m (y z : Config n) (d : Nat), InV M y → m + 1 ≤ y.head → run M d y = some z →
      ∃ x, InV M x ∧ run M (d + m) x = some z := by
  intro m; induction m with
  | zero => intro y z d hy _ h; exact ⟨y, hy, h⟩
  | succ m ih =>
    intro y z d hy hh h
    obtain ⟨c, hc, hs, hch⟩ := has_pred M hp hfed y hy (by omega)
    obtain ⟨x, hx, hrx⟩ := ih c z (d + 1) hc (by omega) (by rw [run_succ' M _ _ _ hs]; exact h)
    exact ⟨x, hx, by rw [show d + (m + 1) = d + 1 + m by omega]; exact hrx⟩

theorem fd_spec : ∀ (τ e : List (Fin 2)), τ.length = e.length → τ ≠ e →
    fd τ e < τ.length ∧ splice e τ (fd τ e) = τ
  | [], [], _, h => (h rfl).elim
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: τ, b :: e, hl, hne => by
    by_cases hab : a = b
    · subst hab
      have hne' : τ ≠ e := fun h => hne (by rw [h])
      obtain ⟨h1, h2⟩ := fd_spec τ e (by simpa using hl) hne'
      simp only [fd, if_true, List.length_cons]
      refine ⟨by omega, ?_⟩
      unfold splice at h2 ⊢
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      rw [h2]
    · simp only [fd, if_neg hab, List.length_cons, splice, List.take_zero, List.drop_zero, List.nil_append]
      exact ⟨by omega, trivial⟩

/-- **Lemma 2 (mimic)**, distance form: for `τ ≠ e` the sink `(X, 0, τ)` has a configuration of `V'` at
distance `2 fd(τ, e) + 1`. -/
theorem mimic {n : Nat} (M : Machine n) (hb : Balanced M) (hp : ∀ s, s < n → Pure M s) (hfed : Fed M)
    (cfg : Nat → Config n) (t : Nat) (hr : IsRun M cfg t) (h0 : (cfg t).head = 0)
    (i0 : Nat) (hi0 : i0 ≤ t) (hvn : (cfg i0).head = n)
    (τ : List (Fin 2)) (hτl : τ.length = n) (hne : τ ≠ (cfg t).tape) :
    ∃ x, InV M x ∧ run M (2 * fd τ (cfg t).tape + 1) x = some ⟨(cfg t).state, 0, τ⟩ := by
  have hlen : ∀ i, i ≤ t → (cfg i).tape.length = n := fun i hi => (hr.inV i hi).1
  have he := hlen t (Nat.le_refl _)
  obtain ⟨hk, hsp⟩ := fd_spec τ (cfg t).tape (by rw [hτl, he]) hne
  generalize hkd : fd τ (cfg t).tape = k at hk hsp
  rw [hτl] at hk
  obtain ⟨j, hjt, hj, hall⟩ := exists_last (fun i => k + 1 ≤ (cfg i).head) t i0 hi0 (show k + 1 ≤ (cfg i0).head by omega)
    (show ¬ (k + 1 ≤ (cfg t).head) by omega)
  simp only [Nat.not_le] at hall hj
  have hj1 := hall (j + 1) (by omega) (by omega)
  have hstj := hr.step_ok j hjt
  have hmv := step_moves M _ _ hstj
  have hjk : (cfg j).head = k + 1 := by omega
  have hj1k : (cfg (j + 1)).head = k := by omega
  let y : Nat → Config n := fun i => ⟨(cfg i).state, (cfg i).head, splice (cfg i).tape τ k⟩
  have runy : ∀ m i, j + 1 ≤ i → i + m = t → run M m (y i) = some (y t) := by
    intro m; induction m with
    | zero => intro i _ h; rw [show i = t by omega]; rfl
    | succ m ih =>
      intro i hi h
      have hs := step_splice M (cfg i) (cfg (i + 1)) τ k
        (by have := hall i (by omega) (by omega); omega) (by rw [hlen i (by omega)]; omega)
        (hr.step_ok i (by omega))
      rw [run_succ' M _ _ _ hs]
      exact ih (i + 1) (by omega) (by omega)
  have hyt : y t = ⟨(cfg t).state, 0, τ⟩ := by
    simp only [y, h0]; rw [hsp]
  have hyv : InV M (y (j + 1)) := by
    have hv := hr.inV (j + 1) (by omega)
    refine ⟨?_, hv.2⟩
    simp only [y]; rw [splice_len _ _ _ (by rw [hτl, hlen (j+1) (by omega)]) (by rw [hlen (j+1) (by omega)]; omega)]
    exact hv.1
  have hyl : isLst M (y (j + 1)).state.val := by
    obtain ⟨b, hbv⟩ := exists_get (cfg j).tape ((cfg j).head - 1) (by rw [hlen j (by omega)]; omega)
    exact into_Lst M hp _ (cfg (j + 1)) b (by omega) hbv hstj (by omega)
  obtain ⟨y2, hy2v, hy2s, hy2h⟩ := pred_exists_L M (y (j + 1)) hyv hyl (by simp only [y]; omega)
  have hr2 : run M (t - (j + 1) + 1) y2 = some (y t) := by
    rw [run_succ' M _ _ _ hy2s]; exact runy _ _ (Nat.le_refl _) (by omega)
  obtain ⟨x, hx, hrx⟩ := back_chain M hp hfed k y2 (y t) _ hy2v (by simp only [y] at hy2h; omega) hr2
  have hwalk := head_walk M cfg t hr (t - (j + 1)) (j + 1) (by omega)
  rw [h0, hj1k] at hwalk
  rw [hyt] at hrx
  exact dist_down M hp _ _ x hx hrx _ (by omega)

end Stab
/-! T4 — Case 2b assembled. -/
namespace Stab
open DLBAParity DP017

theorem sum_filter_map {α : Type} (p : α → Bool) (f : α → Nat) : ∀ (l : List α),
    ((l.filter p).map f).sum = (l.map (fun x => if p x then f x else 0)).sum
  | [] => rfl
  | a :: l => by
    have := sum_filter_map p f l
    cases h : p a <;> simp [List.filter, h, this]

theorem n_pow_bound (n : Nat) (hn : 3 ≤ n) : 4 * 2 ^ n ≤ n * 2 ^ n + 2 * n + 4 := by
  rcases Nat.lt_or_ge n 4 with h | h
  · rw [show n = 3 by omega]; decide
  · have := Nat.mul_le_mul_right (2 ^ n) h; omega

/-- **Case 2b**: every L-state is fed by a right-marker entry. -/
theorem case2b {n : Nat} (M : Machine n) (hn : 3 ≤ n) (hb : Balanced M) (hp : ∀ s, s < n → Pure M s)
    (hfed : Fed M) (cfg : Nat → Config n) (t : Nat) (hr : IsRun M cfg t) (h0 : (cfg t).head = 0) :
    t + 1 + 4 * 2 ^ n ≤ n * ((n + 1) * 2 ^ n) + 2 * n + 4 := by
  have he : (cfg t).tape.length = n := (hr.inV t (Nat.le_refl _)).1
  by_cases hvis : ∃ i, i ≤ t ∧ (cfg i).head = n
  · obtain ⟨i0, hi0, hvn⟩ := hvis
    let e := (cfg t).tape
    let A := sinkList (cfg t).state 0 e
    have hA := left_sinks M hb cfg t hr h0
    let D : Config n → Nat := fun z => 2 * fd z.tape e + 1
    have := sink_count M hp cfg t hr A D (sinkList_nodup _ _ _)
      (fun y hy => ⟨(hA y hy).1, (hA y hy).2.1⟩)
      (by
        intro y hy
        have hy' := hy
        rw [mem_sinkList] at hy'
        obtain ⟨τ, hl, hne, rfl⟩ := hy'
        exact mimic M hb hp hfed cfg t hr h0 i0 hi0 hvn τ hl hne)
      [] [] (by simp) (by simp) (by simp) (by simp)
    have hsum : (A.map (fun z => D z + 1)).sum = ((allTapes n).map (gv e)).sum := by
      simp only [A, sinkList, List.map_map]
      rw [sum_filter_map]
      apply sum_map_congr; intro x _
      simp only [Function.comp, D, gv, decide_eq_true_eq]
      by_cases h : x = e <;> simp [h]
    have hv2 : ((allTapes n).map (gv e)).sum + 2 * n + 4 = 4 * 2 ^ n := by
      have := sum_v2 e; rwa [show e.length = n from he] at this
    simp only [List.length_nil] at this
    rw [hsum] at this
    omega
  · -- the run never visits cell n: all n·2^n configurations on cell n are unvisited
    let U := (List.finRange n).flatMap (fun s => blockList s n)
    have hU : U.Nodup := by
      unfold List.Nodup
      rw [List.pairwise_flatMap]
      refine ⟨fun s _ => blockList_nodup s n, ?_⟩
      apply List.Pairwise.imp_of_mem _ (List.nodup_finRange n)
      intro s s' _ _ hne x hx y hy e
      rw [mem_blockList] at hx hy
      obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy
      simp at e; exact hne e.1
    have hmem : ∀ x ∈ U, x.head = n ∧ InV M x := by
      intro x hx
      simp only [U, List.mem_flatMap] at hx
      obtain ⟨s, _, hx⟩ := hx
      rw [mem_blockList] at hx
      obtain ⟨τ, hl, rfl⟩ := hx
      exact ⟨rfl, hl, Or.inl ⟨show 1 ≤ n by omega, Nat.le_refl n⟩⟩
    have := frame M cfg t hr U [] hU (fun x hx => (hmem x hx).2)
      (by intro x hx i hi e; exact absurd ⟨i, hi, by rw [e]; exact (hmem x hx).1⟩ hvis)
    have hlen : U.length = n * 2 ^ n := by
      simp only [U, List.length_flatMap, blockList_len]
      rw [sum_map_const, List.length_finRange]
    have := n_pow_bound n hn
    simp only [List.length_nil] at *
    omega

end Stab
/-! T4 — L9: left-halting runs (any start). -/
namespace Stab
open DLBAParity DP017

theorem t4_left {n : Nat} (M : Machine n) (hn : 3 ≤ n) (hb : Balanced M) (hp : ∀ s, s < n → Pure M s)
    (cfg : Nat → Config n) (t : Nat) (hr : IsRun M cfg t) (h0 : (cfg t).head = 0) :
    t + 1 + 4 * 2 ^ n ≤ n * ((n + 1) * 2 ^ n) + 2 * n + 4 := by
  by_cases hfed : Fed M
  · exact case2b M hn hb hp hfed cfg t hr h0
  · unfold Fed at hfed
    simp only [Classical.not_forall, not_exists, not_and] at hfed
    obtain ⟨S', hS, hnf⟩ := hfed
    have := case2a M hn hb hp cfg t hr h0 S' hS (fun p hpr h => hnf p hpr h)
    omega

end Stab
/-! T4 — L10: the mirror machine (right-halting runs). -/
namespace Stab
open DLBAParity DP017

def mirCell : Cell → Cell
  | .lend => .rend
  | .rend => .lend
  | .work a => .work a

def mirDir : Dir → Dir
  | .L => .R
  | .R => .L

def mirM {n : Nat} (M : Machine n) : Machine n :=
  ⟨fun s c => (M.δ s (mirCell c)).map (fun x => (x.1, mirCell x.2.1, mirDir x.2.2))⟩

def mirC {n : Nat} (c : Config n) : Config n := ⟨c.state, n + 1 - c.head, c.tape.reverse⟩

theorem reverse_set (l : List (Fin 2)) (i : Nat) (w : Fin 2) (hi : i < l.length) :
    (l.set i w).reverse = l.reverse.set (l.length - 1 - i) w := by
  apply List.ext_getElem?; intro j
  rcases Nat.lt_or_ge j l.length with hj | hj
  · rw [List.getElem?_reverse (by simp; omega), List.getElem?_set, List.getElem?_set,
      List.getElem?_reverse hj]
    simp only [List.length_set, List.length_reverse]
    by_cases h : i = l.length - 1 - j
    · rw [if_pos h]; simp [show l.length - 1 - i = j by omega, hi, hj]
    · rw [if_neg h, if_neg (by omega)]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem read_mir {n : Nat} (c : Config n) (hl : c.tape.length = n) (hh : c.head ≤ n + 1) :
    DLBAParity.read (mirC c) = mirCell (DLBAParity.read c) := by
  unfold DLBAParity.read mirC
  by_cases h0 : c.head = 0
  · simp [h0, mirCell]
    rw [List.getElem?_eq_none (by simp; omega)]
  · by_cases hn : c.head = n + 1
    · simp [hn, mirCell, hl]
    · have h1 : n + 1 - c.head ≠ 0 := by omega
      simp only [h1, h0, if_false]
      rw [List.getElem?_reverse (by omega)]
      simp only [hl]
      rw [show n - 1 - (n + 1 - c.head - 1) = c.head - 1 by omega]
      obtain ⟨b, hb⟩ := exists_get c.tape (c.head - 1) (by omega)
      rw [hb]; rfl

theorem mirCell_mirCell (x : Cell) : mirCell (mirCell x) = x := by cases x <;> rfl

theorem step_mir {n : Nat} (M : Machine n) (c : Config n) (hl : c.tape.length = n) (hh : c.head ≤ n + 1) :
    step (mirM M) (mirC c) = (step M c).map mirC := by
  have hr := read_mir c hl hh
  unfold step
  rw [hr]
  simp only [mirM, mirC, mirCell_mirCell]
  rcases hδ : M.δ c.state (DLBAParity.read c) with _ | ⟨q, a, d⟩
  · simp
  · by_cases h0 : c.head = 0
    · have rc : DLBAParity.read c = .lend := by simp [DLBAParity.read, h0]
      rw [rc]
      cases a <;> cases d <;> simp [mirCell, mirDir, h0, hl]
      simp [mirC]
    · by_cases hn : c.head = n + 1
      · have rc : DLBAParity.read c = .rend := by simp [DLBAParity.read, hn, hl]
        rw [rc]
        cases a <;> cases d <;> simp [mirCell, mirDir, hn, hl]
        simp [mirC]
      · obtain ⟨b, hb⟩ := exists_get c.tape (c.head - 1) (by omega)
        have rc : DLBAParity.read c = .work b := read_work c b h0 hb
        rw [rc]
        rcases a with _ | w | _ <;> cases d <;> simp [mirCell, mirDir, h0, hn, hl]
        all_goals (have ht : (c.tape.set (c.head - 1) w).reverse = c.tape.reverse.set (n + 1 - c.head - 1) w := (by
          rw [reverse_set _ _ _ (by omega), hl, show n - 1 - (c.head - 1) = n + 1 - c.head - 1 by omega]))
        · refine ⟨by omega, ?_⟩
          simp only [mirC, List.length_set, hl, ht]
          congr 1; omega
        · have e1 : n + 1 - c.head ≠ 0 := by omega
          have e2 : c.head ≤ n := by omega
          simp only [e1, e2, mirC, ht, ite_false, ite_true, if_false, if_true]
          congr 2

end Stab
/-! T4 — L10 transfer through the mirror, L11 the uniform bound. -/
namespace Stab
open DLBAParity DP017

def mf {n : Nat} : (Fin n × Cell × Dir) → (Fin n × Cell × Dir) := fun x => (x.1, mirCell x.2.1, mirDir x.2.2)

theorem rawR_map {n : Nat} (o : Option (Fin n × Cell × Dir)) : rawR (o.map mf) = rawL o := by
  rcases o with _ | ⟨q, a, d⟩
  · rfl
  · cases a <;> cases d <;> rfl

theorem rawL_map {n : Nat} (o : Option (Fin n × Cell × Dir)) : rawL (o.map mf) = rawR o := by
  rcases o with _ | ⟨q, a, d⟩
  · rfl
  · cases a <;> cases d <;> rfl

theorem resR_mir {n : Nat} (M : Machine n) (e : Nat) : resR (mirM M) e = resL M e := by
  unfold resR resL
  split
  · exact rawR_map _
  · rfl

theorem resL_mir {n : Nat} (M : Machine n) (e : Nat) : resL (mirM M) e = resR M e := by
  unfold resR resL
  split
  · exact rawL_map _
  · rfl

theorem sigR_mir {n : Nat} (M : Machine n) : sigR (mirM M) = sigL M := by
  funext k; unfold sigR sigL; simp only [resR_mir]

theorem sigL_mir {n : Nat} (M : Machine n) : sigL (mirM M) = sigR M := by
  funext k; unfold sigR sigL; simp only [resL_mir]

theorem bal_mir {n : Nat} (M : Machine n) (hb : Balanced M) : Balanced (mirM M) := by
  unfold Balanced nR nL at *; rw [sigR_mir, sigL_mir]; exact ⟨hb.2, hb.1⟩

theorem pure_mir {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) : ∀ s, s < n → Pure (mirM M) s := by
  intro s hs; unfold Pure; rw [sigR_mir, sigL_mir]
  rcases hp s hs with h | h
  · right; exact ⟨h.2, h.1⟩
  · left; exact ⟨h.2, h.1⟩

theorem inV_mir {n : Nat} (M : Machine n) (c : Config n) (hc : InV M c) : InV (mirM M) (mirC c) := by
  refine ⟨by simp [mirC, hc.1], ?_⟩
  unfold isRst isLst; rw [sigR_mir, sigL_mir]
  simp only [mirC]
  rcases hc.2 with h | h | h
  · left; omega
  · right; right; exact ⟨by omega, h.2.2, h.2.1⟩
  · right; left; exact ⟨by omega, h.2.2, h.2.1⟩

theorem mirC_inj {n : Nat} (c c' : Config n) (h1 : c.head ≤ n + 1) (h2 : c'.head ≤ n + 1)
    (e : mirC c = mirC c') : c = c' := by
  simp only [mirC, Config.mk.injEq, List.reverse_inj] at e
  obtain ⟨a, b, d⟩ := e
  cases c; cases c'; simp_all; omega

theorem inV_head {n : Nat} (M : Machine n) (c : Config n) (hc : InV M c) : c.head ≤ n + 1 := by
  rcases hc.2 with h | h | h <;> omega

theorem isRun_mir {n : Nat} (M : Machine n) (cfg : Nat → Config n) (t : Nat) (hr : IsRun M cfg t) :
    IsRun (mirM M) (fun i => mirC (cfg i)) t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hv := hr.inV i (by omega)
    rw [step_mir M _ hv.1 (inV_head M _ hv), hr.step_ok i hi]; rfl
  · have hv := hr.inV t (Nat.le_refl _)
    rw [step_mir M _ hv.1 (inV_head M _ hv), hr.halt]; rfl
  · intro i hi; exact inV_mir M _ (hr.inV i hi)
  · intro i j hij hj e
    exact hr.norep i j hij hj (mirC_inj _ _ (inV_head M _ (hr.inV i (by omega))) (inV_head M _ (hr.inV j hj)) e)

/-- The core of T4: any halting run of an RC machine inside `V'`. -/
theorem t4_run {n : Nat} (M : Machine n) (hn : 3 ≤ n) (hb : Balanced M) (hp : ∀ s, s < n → Pure M s)
    (cfg : Nat → Config n) (t : Nat) (hr : IsRun M cfg t) :
    t + 1 + 4 * 2 ^ n ≤ n * ((n + 1) * 2 ^ n) + 2 * n + 4 := by
  have hv := hr.inV t (Nat.le_refl _)
  rcases sink_marker M hb _ hv hr.halt with h0 | h1
  · exact t4_left M hn hb hp cfg t hr h0
  · exact t4_left (mirM M) hn (bal_mir M hb) (pure_mir M hp) _ t (isRun_mir M cfg t hr)
      (by simp [mirC, h1])

theorem arith_t4 (n t : Nat) (hn : 3 ≤ n) (h : t + 1 + 4 * 2 ^ n ≤ n * ((n + 1) * 2 ^ n) + 2 * n + 4) :
    t ≤ (n * n + n - 4) * 2 ^ n + 2 * n + 3 := by
  have e1 : n * ((n + 1) * 2 ^ n) = (n * n + n) * 2 ^ n := by
    rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
  have e2 : (n * n + n - 4) * 2 ^ n + 4 * 2 ^ n = (n * n + n) * 2 ^ n := by
    rw [← Nat.add_mul]; congr 1
    have : 4 ≤ n * n + n := by have := Nat.mul_le_mul hn hn; omega
    omega
  omega

/-- **T4 (uniform form).** An RC machine (balanced, every state pure) with `n ≥ 3` states, started on a
work cell of a tape of `n` cells, that halts after `t` steps, has `t ≤ (n² + n - 4)·2ⁿ + 2n + 3`
(halting on either marker). -/
theorem t4_uniform {n : Nat} (M : Machine n) (hn : 3 ≤ n) (hb : Balanced M) (hp : ∀ s, s < n → Pure M s)
    (c0 : Config n) (hl : c0.tape.length = n) (h1 : 1 ≤ c0.head) (h2 : c0.head ≤ n) (t : Nat)
    (hh : HaltsAt M c0 t) : t ≤ (n * n + n - 4) * 2 ^ n + 2 * n + 3 :=
  arith_t4 n t hn (t4_run M hn hb hp _ t (isRun_of M hp c0 t ⟨hl, Or.inl ⟨h1, h2⟩⟩ hh))

theorem t4_bb (n : Nat) (h : 0 < n) (hn : 3 ≤ n) (M : Machine n) (hb : Balanced M)
    (hp : ∀ s, s < n → Pure M s) (t : Nat) (hh : HaltsAt M (bbStart n h) t) :
    t ≤ (n * n + n - 4) * 2 ^ n + 2 * n + 3 :=
  t4_uniform M hn hb hp _ (by simp [bbStart]) (by simp [bbStart]) (by simp [bbStart]; omega) t hh

end Stab
