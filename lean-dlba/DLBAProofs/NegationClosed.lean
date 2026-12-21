import DLBAParity.Lemmas
/-!
# DP-009 `NegationClosed`

Deciding by halting for binary DLBAs is closed under negation:
`∀ f : Nat → Prop, HaltDecides f → HaltDecides (fun n => ¬ f n)`.

Proof via Sipser's (1980) space-bounded backward-DFS theorem:
Given a `q`-state binary DLBA `M` deciding `f` on `unaryInput` of tape length `L = n + 2`,
we construct a binary DLBA `M'` operating in the exact same `L` work cells (with no extra
alphabet symbols or tape tracks) that enumerates every valid configuration `c` of `M` on
length-`L` tapes in lexicographical order `(tape, head, state)`. For each halting
configuration `c_halt` of `M`, `M'` performs a stack-free backward DFS over the finite
predecessor tree rooted at `c_halt` (using `M`'s determinism to backtrack via 1 forward
step). If any tree contains `unaryInput`, `M'` enters an infinite loop; if all halting
configurations are exhausted without encountering `unaryInput`, `M'` halts.
-/

namespace DLBAParity.Solved

/-! ## Section 1: Generic-state DLBA and transport to `Machine Q` -/

private structure GMachine (S : Type) where
  δ : S → Cell → Option (S × Cell × Dir)

private structure GConfig (S : Type) where
  state : S
  head : Nat
  tape : List (Fin 2)

private def gread {S : Type} (c : GConfig S) : Cell :=
  if c.head = 0 then .lend
  else match c.tape[c.head - 1]? with
    | some a => .work a
    | none => .rend

private def gstep {S : Type} (M : GMachine S) (c : GConfig S) : Option (GConfig S) :=
  match M.δ c.state (gread c) with
  | none => none
  | some (q', s, d) =>
    let tape? : Option (List (Fin 2)) :=
      match gread c, s with
      | .lend, .lend => some c.tape
      | .rend, .rend => some c.tape
      | .work _, .work b => some (c.tape.set (c.head - 1) b)
      | _, _ => none
    match tape?, d with
    | none, _ => none
    | some t, .L => if c.head = 0 then none else some ⟨q', c.head - 1, t⟩
    | some t, .R => if c.head ≤ c.tape.length then some ⟨q', c.head + 1, t⟩ else none

private def grun {S : Type} (M : GMachine S) : Nat → GConfig S → Option (GConfig S)
  | 0, c => some c
  | t + 1, c => (gstep M c).bind (grun M t)

private theorem grun_add {S : Type} (M : GMachine S) (a b : Nat) (c : GConfig S) :
    grun M (a + b) c = (grun M a c).bind (grun M b) := by
  induction a generalizing c with
  | zero => simp [grun]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [grun]
    cases gstep M c with
    | none => rfl
    | some c' => simpa using ih c'

private def GHaltsAt {S : Type} (M : GMachine S) (c : GConfig S) (t : Nat) : Prop :=
  ∃ c', grun M t c = some c' ∧ gstep M c' = none

private def GHalts {S : Type} (M : GMachine S) (c : GConfig S) : Prop :=
  ∃ t, GHaltsAt M c t

private def GReaches {S : Type} (M : GMachine S) (c1 c2 : GConfig S) : Prop :=
  ∃ t, grun M t c1 = some c2

private theorem GReaches.refl {S : Type} {M : GMachine S} (c : GConfig S) :
    GReaches M c c := ⟨0, rfl⟩

private theorem GReaches.step {S : Type} {M : GMachine S} {c1 c2 : GConfig S}
    (h : gstep M c1 = some c2) : GReaches M c1 c2 :=
  ⟨1, by simp [grun, h]⟩

private theorem GReaches.trans {S : Type} {M : GMachine S} {c1 c2 c3 : GConfig S}
    (h1 : GReaches M c1 c2) (h2 : GReaches M c2 c3) : GReaches M c1 c3 := by
  rcases h1 with ⟨t1, ht1⟩
  rcases h2 with ⟨t2, ht2⟩
  exact ⟨t1 + t2, by rw [grun_add, ht1]; exact ht2⟩

private theorem ghalts_of_reaches {S : Type} {M : GMachine S} {c1 c2 : GConfig S}
    (hr : GReaches M c1 c2) (hh : GHalts M c2) : GHalts M c1 := by
  rcases hr with ⟨t1, ht1⟩
  rcases hh with ⟨t2, c', ht2, hnone⟩
  exact ⟨t1 + t2, c', by rw [grun_add, ht1]; exact ht2, hnone⟩

private theorem not_ghalts_of_reaches {S : Type} {M : GMachine S} {c1 c2 : GConfig S}
    (hr : GReaches M c1 c2) (hnh : ¬ GHalts M c2) : ¬ GHalts M c1 := by
  intro ⟨t, c', ht, hnone⟩
  rcases hr with ⟨t1, ht1⟩
  by_cases hle : t1 ≤ t
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [grun_add, ht1] at ht
    exact hnh ⟨r, c', ht, hnone⟩
  · have hgt : t + 1 ≤ t1 := by omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hgt
    rw [grun_add, grun_add, ht] at ht1
    simp [grun, hnone] at ht1

private structure FinBij (S : Type) (Q : Nat) where
  enc : S → Fin Q
  dec : Fin Q → S
  dec_enc : ∀ s, dec (enc s) = s
  enc_dec : ∀ i, enc (dec i) = i

private def toMachine {S : Type} {Q : Nat} (M : GMachine S) (B : FinBij S Q) : Machine Q where
  δ i cell := (M.δ (B.dec i) cell).map fun (s', w, d) => (B.enc s', w, d)

private def mapCfg {S : Type} {Q : Nat} (B : FinBij S Q) (c : GConfig S) : Config Q :=
  ⟨B.enc c.state, c.head, c.tape⟩

private theorem step_toMachine {S : Type} {Q : Nat} (M : GMachine S) (B : FinBij S Q)
    (c : GConfig S) :
    step (toMachine M B) (mapCfg B c) = (gstep M c).map (mapCfg B) := by
  have hread : read (mapCfg B c) = gread c := rfl
  unfold step gstep toMachine
  rw [hread]
  simp only [mapCfg, B.dec_enc]
  cases M.δ c.state (gread c) with
  | none => rfl
  | some v =>
    rcases v with ⟨s', w, d⟩
    simp only [Option.map_some]
    by_cases h0 : c.head = 0 <;> by_cases hle : c.head ≤ c.tape.length <;> cases gread c <;> cases w <;> cases d <;> simp [mapCfg, h0, hle]

private theorem run_toMachine {S : Type} {Q : Nat} (M : GMachine S) (B : FinBij S Q)
    (t : Nat) (c : GConfig S) :
    run (toMachine M B) t (mapCfg B c) = (grun M t c).map (mapCfg B) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    simp only [run, grun, step_toMachine]
    cases gstep M c with
    | none => rfl
    | some c' => exact ih c'

private theorem halts_toMachine_iff {S : Type} {Q : Nat} (M : GMachine S) (B : FinBij S Q)
    (c : GConfig S) :
    Halts (toMachine M B) (mapCfg B c) ↔ GHalts M c := by
  constructor
  · intro ⟨t, c', hrun, hstep⟩
    rw [run_toMachine] at hrun
    cases hgr : grun M t c with
    | none => simp [hgr] at hrun
    | some gc' =>
      rw [hgr] at hrun
      simp only [Option.map_some, Option.some.injEq] at hrun
      subst hrun
      rw [step_toMachine] at hstep
      cases hgs : gstep M gc' with
      | none => exact ⟨t, gc', hgr, hgs⟩
      | some _ => simp [hgs] at hstep
  · intro ⟨t, gc', hgr, hgs⟩
    refine ⟨t, mapCfg B gc', ?_, ?_⟩
    · rw [run_toMachine, hgr]; rfl
    · rw [step_toMachine, hgs]; rfl

/-! ## Section 2: `FinBij` combinators -/

private def FinBij.unit : FinBij Unit 1 where
  enc _ := ⟨0, by decide⟩
  dec _ := ()
  dec_enc _ := rfl
  enc_dec i := Fin.ext (by have := i.isLt; omega)

private def FinBij.fin (n : Nat) : FinBij (Fin n) n where
  enc i := i
  dec i := i
  dec_enc _ := rfl
  enc_dec _ := rfl

private def FinBij.sum {A B : Type} {m n : Nat} (eA : FinBij A m) (eB : FinBij B n) :
    FinBij (A ⊕ B) (m + n) where
  enc
    | .inl a => ⟨(eA.enc a).val, by omega⟩
    | .inr b => ⟨m + (eB.enc b).val, by omega⟩
  dec i :=
    if h : i.val < m then .inl (eA.dec ⟨i.val, h⟩)
    else .inr (eB.dec ⟨i.val - m, by omega⟩)
  dec_enc x := by
    cases x with
    | inl a =>
      have h : (eA.enc a).val < m := (eA.enc a).isLt
      simp [h, eA.dec_enc]
    | inr b =>
      have h : ¬ (m + (eB.enc b).val < m) := by omega
      have hsub : m + (eB.enc b).val - m = (eB.enc b).val := by omega
      simp [h, hsub, eB.dec_enc]
  enc_dec i := by
    by_cases h : i.val < m
    · simp [h, eA.enc_dec]
    · simp only [h, ↓reduceDIte]
      have hsub := eB.enc_dec ⟨i.val - m, by omega⟩
      apply Fin.ext
      dsimp
      have hv : (eB.enc (eB.dec ⟨i.val - m, by omega⟩)).val = i.val - m := congrArg Fin.val hsub
      omega

private def FinBij.prod {A B : Type} {m n : Nat} (hn : 0 < n)
    (eA : FinBij A m) (eB : FinBij B n) : FinBij (A × B) (m * n) where
  enc p := ⟨(eA.enc p.1).val * n + (eB.enc p.2).val, by
    have ha := (eA.enc p.1).isLt
    have hb := (eB.enc p.2).isLt
    have h1 : (eA.enc p.1).val + 1 ≤ m := ha
    have h2 : ((eA.enc p.1).val + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega⟩
  dec i := (eA.dec ⟨i.val / n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm m n))⟩,
            eB.dec ⟨i.val % n, Nat.mod_lt i.val hn⟩)
  dec_enc p := by
    rcases p with ⟨a, b⟩
    have hb := (eB.enc b).isLt
    have hdiv : ((eA.enc a).val * n + (eB.enc b).val) / n = (eA.enc a).val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hb, Nat.add_zero]
    have hmod : ((eA.enc a).val * n + (eB.enc b).val) % n = (eB.enc b).val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    apply Prod.ext
    · dsimp; simp [hdiv, eA.dec_enc]
    · dsimp; simp [hmod, eB.dec_enc]
  enc_dec i := by
    apply Fin.ext
    dsimp
    rw [eA.enc_dec, eB.enc_dec]
    dsimp
    rw [Nat.mul_comm, Nat.div_add_mod]

/-! ## Section 3: Valid configurations and finite-state halt bound -/

private def ValidCfg {q : Nat} (L : Nat) (c : Config q) : Prop :=
  c.tape.length = L ∧ c.head ≤ L + 1

private theorem step_preserves_valid {q : Nat} {L : Nat} {M : Machine q}
    {c c' : Config q} (hv : ValidCfg L c) (hs : step M c = some c') : ValidCfg L c' := by
  unfold step at hs
  cases hδ : M.δ c.state (read c) with
  | none => simp [hδ] at hs
  | some v =>
    rcases v with ⟨q', s, d⟩
    simp only [hδ] at hs
    cases hr : read c <;> cases s <;> simp [hr] at hs
    · cases d <;> simp at hs
      · rcases hs with ⟨_, rfl⟩; exact ⟨hv.1, by have := hv.2; dsimp; omega⟩
      · rcases hs with ⟨hle, rfl⟩; exact ⟨hv.1, by rw [hv.1] at hle; dsimp; omega⟩
    · cases d <;> simp at hs
      · rcases hs with ⟨_, rfl⟩; exact ⟨by simp [hv.1], by have := hv.2; dsimp; omega⟩
      · rcases hs with ⟨hle, rfl⟩; exact ⟨by simp [hv.1], by rw [hv.1] at hle; dsimp; omega⟩
    · cases d <;> simp at hs
      · rcases hs with ⟨_, rfl⟩; exact ⟨hv.1, by have := hv.2; dsimp; omega⟩
      · rcases hs with ⟨hle, rfl⟩; exact ⟨hv.1, by rw [hv.1] at hle; dsimp; omega⟩

private theorem run_preserves_valid {q : Nat} {L : Nat} {M : Machine q}
    {c c' : Config q} (t : Nat) (hv : ValidCfg L c) (hr : run M t c = some c') :
    ValidCfg L c' := by
  induction t generalizing c with
  | zero => simp [run] at hr; subst hr; exact hv
  | succ t ih =>
    simp only [run] at hr
    cases hs : step M c with
    | none => simp [hs] at hr
    | some c1 =>
      rw [hs] at hr
      exact ih (step_preserves_valid hv hs) hr

private theorem no_halt_from_cycle {q : Nat} (M : Machine q) (c : Config q) (k : Nat)
    (hk : 0 < k) (hcyc : run M k c = some c) : ∀ t, ¬ HaltsAt M c t := by
  have hmod : ∀ m, ∃ d, run M m c = some d := by
    intro m
    refine Nat.strongRecOn (motive := fun m => ∃ d, run M m c = some d) m ?_
    intro m ih
    by_cases hlt : m < k
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
      rw [hr, run_add] at hcyc
      cases hrm : run M m c with
      | none => simp [hrm] at hcyc
      | some d => exact ⟨d, rfl⟩
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
      obtain ⟨d, hd⟩ := ih r (by omega)
      rw [hr, run_add, hcyc]
      exact ⟨d, hd⟩
  intro t ⟨c', hrt, hst⟩
  obtain ⟨d, hd⟩ := hmod (t + 1)
  rw [run_add, hrt] at hd
  simp [run, hst] at hd

private theorem pigeonhole :
    ∀ (B : Nat) (f : Nat → Nat), (∀ i ≤ B, f i < B) →
      ∃ i j, i < j ∧ j ≤ B ∧ f i = f j := by
  intro B
  induction B with
  | zero =>
    intro f hf
    have := hf 0 (Nat.le_refl 0)
    omega
  | succ B ih =>
    intro f hf
    by_cases hex : ∃ i ≤ B + 1, f i = B
    · obtain ⟨i, hi, hfi⟩ := hex
      by_cases hex2 : ∃ j ≤ B + 1, j ≠ i ∧ f j = B
      · obtain ⟨j, hj, hne, hfj⟩ := hex2
        by_cases hlt : i < j
        · exact ⟨i, j, hlt, hj, by rw [hfi, hfj]⟩
        · exact ⟨j, i, by omega, hi, by rw [hfi, hfj]⟩
      · let g : Nat → Nat := fun k => if k < i then f k else f (k + 1)
        have hg : ∀ k ≤ B, g k < B := by
          intro k hk
          dsimp [g]
          split
          · rename_i hki
            have h1 := hf k (by omega)
            have h2 : f k ≠ B := fun heq => hex2 ⟨k, by omega, by omega, heq⟩
            omega
          · rename_i hki
            have h1 := hf (k + 1) (by omega)
            have h2 : f (k + 1) ≠ B := fun heq => hex2 ⟨k + 1, by omega, by omega, heq⟩
            omega
        obtain ⟨a, b, hab, hb, hgab⟩ := ih g hg
        dsimp [g] at hgab
        split at hgab <;> split at hgab
        · exact ⟨a, b, hab, by omega, hgab⟩
        · exact ⟨a, b + 1, by omega, by omega, hgab⟩
        · omega
        · exact ⟨a + 1, b + 1, by omega, by omega, hgab⟩
    · have hf' : ∀ i ≤ B, f i < B := by
        intro i hi
        have h1 := hf i (by omega)
        have h2 : f i ≠ B := fun heq => hex ⟨i, by omega, heq⟩
        omega
      obtain ⟨i, j, hij, hj, hfeq⟩ := ih f hf'
      exact ⟨i, j, hij, by omega, hfeq⟩

private def encodeTape : List (Fin 2) → Nat
  | [] => 0
  | b :: t => b.val + 2 * encodeTape t

private theorem encodeTape_lt (t : List (Fin 2)) : encodeTape t < 2 ^ t.length := by
  induction t with
  | nil => decide
  | cons b t ih =>
    simp only [encodeTape, List.length_cons, Nat.pow_succ]
    have hb := b.isLt
    omega

private theorem encodeTape_inj : ∀ {t1 t2 : List (Fin 2)},
    t1.length = t2.length → encodeTape t1 = encodeTape t2 → t1 = t2 := by
  intro t1
  induction t1 with
  | nil =>
    intro t2 hlen _
    cases t2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a1 t1 ih =>
    intro t2 hlen heq
    cases t2 with
    | nil => simp at hlen
    | cons a2 t2 =>
      simp only [List.length_cons] at hlen
      simp only [encodeTape] at heq
      have ha1 := a1.isLt
      have ha2 := a2.isLt
      have haval : a1.val = a2.val := by omega
      have hteq : encodeTape t1 = encodeTape t2 := by omega
      rw [Fin.ext haval, ih (by omega) hteq]

private def cfgBound (q L : Nat) : Nat := q * (L + 2) * 2 ^ L

private def encodeCfg {q : Nat} (L : Nat) (c : Config q) : Nat :=
  c.state.val + q * (c.head + (L + 2) * encodeTape c.tape)

private theorem encodeCfg_lt {q L : Nat} {c : Config q} (hv : ValidCfg L c) :
    encodeCfg L c < cfgBound q L := by
  unfold encodeCfg cfgBound
  have hs := c.state.isLt
  have hh : c.head < L + 2 := by have := hv.2; omega
  have ht : encodeTape c.tape < 2 ^ L := by rw [← hv.1]; exact encodeTape_lt c.tape
  have h1 : c.head + (L + 2) * encodeTape c.tape < (L + 2) * 2 ^ L := by
    have hle : encodeTape c.tape + 1 ≤ 2 ^ L := ht
    have hmul : (L + 2) * (encodeTape c.tape + 1) ≤ (L + 2) * 2 ^ L := Nat.mul_le_mul_left _ hle
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hle2 : c.head + (L + 2) * encodeTape c.tape + 1 ≤ (L + 2) * 2 ^ L := h1
  have hmul2 : q * (c.head + (L + 2) * encodeTape c.tape + 1) ≤ q * ((L + 2) * 2 ^ L) :=
    Nat.mul_le_mul_left _ hle2
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at hmul2
  omega

private theorem encodeCfg_inj {q L : Nat} {c1 c2 : Config q}
    (hv1 : ValidCfg L c1) (hv2 : ValidCfg L c2)
    (heq : encodeCfg L c1 = encodeCfg L c2) : c1 = c2 := by
  unfold encodeCfg at heq
  have hs1 := c1.state.isLt
  have hs2 := c2.state.isLt
  have hqpos : 0 < q := by omega
  have hmod1 : (c1.state.val + q * (c1.head + (L + 2) * encodeTape c1.tape)) % q = c1.state.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs1]
  have hmod2 : (c2.state.val + q * (c2.head + (L + 2) * encodeTape c2.tape)) % q = c2.state.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs2]
  have hst : c1.state = c2.state := Fin.ext (by rw [← hmod1, heq, hmod2])
  have hdiv1 : (c1.state.val + q * (c1.head + (L + 2) * encodeTape c1.tape)) / q =
      c1.head + (L + 2) * encodeTape c1.tape := by
    rw [Nat.add_mul_div_left _ _ hqpos, Nat.div_eq_of_lt hs1, Nat.zero_add]
  have hdiv2 : (c2.state.val + q * (c2.head + (L + 2) * encodeTape c2.tape)) / q =
      c2.head + (L + 2) * encodeTape c2.tape := by
    rw [Nat.add_mul_div_left _ _ hqpos, Nat.div_eq_of_lt hs2, Nat.zero_add]
  have hrest : c1.head + (L + 2) * encodeTape c1.tape = c2.head + (L + 2) * encodeTape c2.tape := by
    rw [← hdiv1, heq, hdiv2]
  have hh1 : c1.head < L + 2 := by have := hv1.2; omega
  have hh2 : c2.head < L + 2 := by have := hv2.2; omega
  have hLpos : 0 < L + 2 := by omega
  have hm1 : (c1.head + (L + 2) * encodeTape c1.tape) % (L + 2) = c1.head := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh1]
  have hm2 : (c2.head + (L + 2) * encodeTape c2.tape) % (L + 2) = c2.head := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hh2]
  have hhd : c1.head = c2.head := by rw [← hm1, hrest, hm2]
  have hd1 : (c1.head + (L + 2) * encodeTape c1.tape) / (L + 2) = encodeTape c1.tape := by
    rw [Nat.add_mul_div_left _ _ hLpos, Nat.div_eq_of_lt hh1, Nat.zero_add]
  have hd2 : (c2.head + (L + 2) * encodeTape c2.tape) / (L + 2) = encodeTape c2.tape := by
    rw [Nat.add_mul_div_left _ _ hLpos, Nat.div_eq_of_lt hh2, Nat.zero_add]
  have htp : c1.tape = c2.tape :=
    encodeTape_inj (by rw [hv1.1, hv2.1]) (by rw [← hd1, hrest, hd2])
  cases c1; cases c2; simp only [Config.mk.injEq] at *; exact ⟨hst, hhd, htp⟩

private theorem halt_bound_cfg {q L : Nat} {M : Machine q} {c : Config q} {t : Nat}
    (hv : ValidCfg L c) (ht : HaltsAt M c t) : t < cfgBound q L := by
  by_cases hlt : t < cfgBound q L
  · exact hlt
  · exfalso
    have hge : cfgBound q L ≤ t := Nat.le_of_not_lt hlt
    rcases ht with ⟨c_end, hrt, hst⟩
    have hex : ∀ i ≤ cfgBound q L, ∃ ci, run M i c = some ci ∧ ValidCfg L ci := by
      intro i hi
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show i ≤ t by omega)
      rw [hr, run_add] at hrt
      cases hri : run M i c with
      | none => simp [hri] at hrt
      | some ci => exact ⟨ci, rfl, run_preserves_valid i hv hri⟩
    let f : Nat → Nat := fun i =>
      match run M i c with
      | some ci => encodeCfg L ci
      | none => 0
    have hf : ∀ i ≤ cfgBound q L, f i < cfgBound q L := by
      intro i hi
      obtain ⟨ci, hri, hvi⟩ := hex i hi
      simp [f, hri, encodeCfg_lt hvi]
    obtain ⟨i, j, hij, hj, hfeq⟩ := pigeonhole (cfgBound q L) f hf
    obtain ⟨ci, hri, hvi⟩ := hex i (by omega)
    obtain ⟨cj, hrj, hvj⟩ := hex j hj
    simp only [f, hri, hrj] at hfeq
    have hceq : ci = cj := encodeCfg_inj hvi hvj hfeq
    subst hceq
    have hcyc : run M (j - i) ci = some ci := by
      have hsum : i + (j - i) = j := by omega
      rw [← hsum, run_add, hri] at hrj
      exact hrj
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show i ≤ t by omega)
    rw [hr, run_add, hri] at hrt
    exact no_halt_from_cycle M ci (j - i) (by omega) hcyc r ⟨c_end, hrt, hst⟩


/-! ## Section 4: Sipser backward-DFS machine definition and state bijection -/

private def oppDir : Dir → Dir
  | .L => .R
  | .R => .L

private theorem oppDir_oppDir (d : Dir) : oppDir (oppDir d) = d := by
  cases d <;> rfl

private def encodeChild {q : Nat} (d : Dir) (qp : Fin q) (b : Fin 2) : Fin (4 * q) :=
  ⟨(match d with | .L => 0 | .R => 1) * (2 * q) + qp.val * 2 + b.val, by
    have hq := qp.isLt
    have hb := b.isLt
    cases d <;> simp <;> omega⟩

private def decodeChild {q : Nat} (k : Fin (4 * q)) : Dir × Fin q × Fin 2 :=
  (if k.val < 2 * q then .L else .R,
   ⟨(k.val % (2 * q)) / 2, by
     have hq : 0 < q := by have := k.isLt; omega
     have hmod : k.val % (2 * q) < 2 * q := Nat.mod_lt k.val (by omega)
     omega⟩,
   ⟨k.val % 2, Nat.mod_lt k.val (by decide)⟩)

private theorem decode_encodeChild {q : Nat} (d : Dir) (qp : Fin q) (b : Fin 2) :
    decodeChild (encodeChild d qp b) = (d, qp, b) := by
  have hq := qp.isLt
  have hb := b.isLt
  unfold decodeChild encodeChild
  cases d
  · simp only [Nat.zero_mul, Nat.zero_add]
    have hlt : qp.val * 2 + b.val < 2 * q := by omega
    have hmod : (qp.val * 2 + b.val) % (2 * q) = qp.val * 2 + b.val := Nat.mod_eq_of_lt hlt
    simp only [hlt, ↓reduceIte, hmod]
    refine Prod.ext rfl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
  · simp only [Nat.one_mul]
    have hnotlt : ¬ (2 * q + qp.val * 2 + b.val < 2 * q) := by omega
    have hmod : (2 * q + qp.val * 2 + b.val) % (2 * q) = qp.val * 2 + b.val := by
      have h1 : 2 * q + qp.val * 2 + b.val = (qp.val * 2 + b.val) + 2 * q := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp only [hnotlt, ↓reduceIte, hmod]
    refine Prod.ext rfl (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))

private theorem encode_decodeChild {q : Nat} (k : Fin (4 * q)) :
    let (d, qp, b) := decodeChild k
    encodeChild d qp b = k := by
  have hk := k.isLt
  have hq : 0 < q := by omega
  unfold decodeChild encodeChild
  apply Fin.ext
  by_cases hlt : k.val < 2 * q
  · simp only [hlt, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hlt]
    omega
  · simp only [hlt, ↓reduceIte, Nat.one_mul]
    have hmod : k.val % (2 * q) = k.val - 2 * q := by
      have h1 : k.val = (k.val - 2 * q) + 2 * q := by omega
      conv => lhs; rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega

private def isHaltingCell {q : Nat} (M : Machine q) (st : Fin q) (cell : Cell) : Bool :=
  match cell, M.δ st cell with
  | .lend, some (_, .lend, .R) => false
  | .rend, some (_, .rend, .L) => false
  | .work _, some (_, .work _, _) => false
  | _, _ => true

private theorem read_eq_lend_iff {q : Nat} (c : Config q) :
    read c = .lend ↔ c.head = 0 := by
  unfold read
  split
  · rename_i h; simp [h]
  · rename_i h
    cases c.tape[c.head - 1]? <;> simp [h]

private theorem read_eq_rend_iff {q L : Nat} (c : Config q) (hv : ValidCfg L c) :
    read c = .rend ↔ c.head = L + 1 := by
  unfold read
  by_cases h0 : c.head = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    cases hget : c.tape[c.head - 1]? with
    | some a =>
      have hlt : c.head - 1 < c.tape.length := by
        by_cases h : c.head - 1 < c.tape.length
        · exact h
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget; cases hget
      have hlen := hv.1
      simp only [reduceCtorEq, false_iff]
      omega
    | none =>
      rw [List.getElem?_eq_none_iff] at hget
      have hlen := hv.1
      have hle := hv.2
      simp only [true_iff]
      omega

private theorem read_eq_work_iff {q L : Nat} (c : Config q) (hv : ValidCfg L c) (a : Fin 2) :
    read c = .work a ↔ (1 ≤ c.head ∧ c.head ≤ L ∧ c.tape[c.head - 1]? = some a) := by
  unfold read
  by_cases h0 : c.head = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    cases hget : c.tape[c.head - 1]? with
    | none => simp
    | some b =>
      have hlt : c.head - 1 < c.tape.length := by
        by_cases h : c.head - 1 < c.tape.length
        · exact h
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget; cases hget
      have hlen := hv.1
      constructor
      · intro heq; cases heq; exact ⟨by omega, by omega, rfl⟩
      · intro ⟨_, _, hEq⟩; cases hEq; rfl

private theorem isHaltingCell_iff {q L : Nat} (M : Machine q) (c : Config q) (hv : ValidCfg L c) :
    isHaltingCell M c.state (read c) = true ↔ step M c = none := by
  unfold isHaltingCell step
  cases hr : read c with
  | lend =>
    have hh : c.head = 0 := (read_eq_lend_iff c).mp hr
    cases hδ : M.δ c.state .lend with
    | none => simp
    | some v =>
      rcases v with ⟨q', s, d⟩
      cases s <;> cases d <;> simp [hh]
  | rend =>
    have hh : c.head = L + 1 := (read_eq_rend_iff c hv).mp hr
    have hgt : ¬ (c.head ≤ c.tape.length) := by rw [hv.1, hh]; omega
    have hne : c.head ≠ 0 := by omega
    cases hδ : M.δ c.state .rend with
    | none => simp
    | some v =>
      rcases v with ⟨q', s, d⟩
      cases s <;> cases d <;> simp [hne, hgt]
  | work a =>
    have hw := (read_eq_work_iff c hv a).mp hr
    have hne : c.head ≠ 0 := by omega
    have hle : c.head ≤ c.tape.length := by rw [hv.1]; omega
    cases hδ : M.δ c.state (.work a) with
    | none => simp
    | some v =>
      rcases v with ⟨q', s, d⟩
      cases s <;> cases d <;> simp [hne, hle]

private inductive CoreSt (q : Nat) where
  | initClear
  | initRewind
  | uCheckLend
  | uScanOnes
  | uScanOnes1
  | uExpectZero2
  | uExpectRend
  | uRewind
  | incTape
  | rewindToLend
  | loopForever
  | checkRoot (st : Fin q)
  | dfsVisit (st : Fin q)
  | nextCfg (st : Fin q)
  | dfsChild (st : Fin q) (k : Fin (4 * q + 1))
  | dfsTestPred (st : Fin q) (k : Fin (4 * q))

private inductive St (q : Nat) where
  | main (s : CoreSt q)
  | bounceL (s : CoreSt q)
  | bounceR (s : CoreSt q)

private def CoreFlat (q : Nat) : Type :=
  Unit ⊕ Fin 10 ⊕ Fin q ⊕ Fin q ⊕ Fin q ⊕ (Fin q × Fin (4 * q + 1)) ⊕ (Fin q × Fin (4 * q))

private def coreToFlat {q : Nat} : CoreSt q → CoreFlat q
  | .initClear => .inl ()
  | .initRewind => .inr (.inl ⟨0, by decide⟩)
  | .uCheckLend => .inr (.inl ⟨1, by decide⟩)
  | .uScanOnes => .inr (.inl ⟨2, by decide⟩)
  | .uScanOnes1 => .inr (.inl ⟨3, by decide⟩)
  | .uExpectZero2 => .inr (.inl ⟨4, by decide⟩)
  | .uExpectRend => .inr (.inl ⟨5, by decide⟩)
  | .uRewind => .inr (.inl ⟨6, by decide⟩)
  | .incTape => .inr (.inl ⟨7, by decide⟩)
  | .rewindToLend => .inr (.inl ⟨8, by decide⟩)
  | .loopForever => .inr (.inl ⟨9, by decide⟩)
  | .checkRoot st => .inr (.inr (.inl st))
  | .dfsVisit st => .inr (.inr (.inr (.inl st)))
  | .nextCfg st => .inr (.inr (.inr (.inr (.inl st))))
  | .dfsChild st k => .inr (.inr (.inr (.inr (.inr (.inl (st, k))))))
  | .dfsTestPred st k => .inr (.inr (.inr (.inr (.inr (.inr (st, k))))))

private def flatToCore {q : Nat} : CoreFlat q → CoreSt q
  | .inl () => .initClear
  | .inr (.inl ⟨0, _⟩) => .initRewind
  | .inr (.inl ⟨1, _⟩) => .uCheckLend
  | .inr (.inl ⟨2, _⟩) => .uScanOnes
  | .inr (.inl ⟨3, _⟩) => .uScanOnes1
  | .inr (.inl ⟨4, _⟩) => .uExpectZero2
  | .inr (.inl ⟨5, _⟩) => .uExpectRend
  | .inr (.inl ⟨6, _⟩) => .uRewind
  | .inr (.inl ⟨7, _⟩) => .incTape
  | .inr (.inl ⟨8, _⟩) => .rewindToLend
  | .inr (.inl ⟨9, _⟩) => .loopForever
  | .inr (.inr (.inl st)) => .checkRoot st
  | .inr (.inr (.inr (.inl st))) => .dfsVisit st
  | .inr (.inr (.inr (.inr (.inl st)))) => .nextCfg st
  | .inr (.inr (.inr (.inr (.inr (.inl (st, k)))))) => .dfsChild st k
  | .inr (.inr (.inr (.inr (.inr (.inr (st, k)))))) => .dfsTestPred st k

private theorem flatToCore_coreToFlat {q : Nat} (s : CoreSt q) : flatToCore (coreToFlat s) = s := by
  cases s <;> rfl

private theorem coreToFlat_flatToCore {q : Nat} (x : CoreFlat q) : coreToFlat (flatToCore x) = x := by
  rcases x with ⟨⟩ | i | st | st | st | ⟨st, k⟩ | ⟨st, k⟩
  · rfl
  · rcases i with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
    | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private def coreCard (q : Nat) : Nat :=
  1 + (10 + (q + (q + (q + (q * (4 * q + 1) + q * (4 * q))))))

private def coreFlatBij (q : Nat) (hq : 0 < q) : FinBij (CoreFlat q) (coreCard q) :=
  FinBij.sum FinBij.unit
    (FinBij.sum (FinBij.fin 10)
      (FinBij.sum (FinBij.fin q)
        (FinBij.sum (FinBij.fin q)
          (FinBij.sum (FinBij.fin q)
            (FinBij.sum
              (FinBij.prod (by omega) (FinBij.fin q) (FinBij.fin (4 * q + 1)))
              (FinBij.prod (by omega) (FinBij.fin q) (FinBij.fin (4 * q))))))))

private def coreBij (q : Nat) (hq : 0 < q) : FinBij (CoreSt q) (coreCard q) :=
  let B := coreFlatBij q hq
  { enc := fun s => B.enc (coreToFlat s)
    dec := fun i => flatToCore (B.dec i)
    dec_enc := fun s => by rw [B.dec_enc, flatToCore_coreToFlat]
    enc_dec := fun i => by rw [coreToFlat_flatToCore, B.enc_dec] }

private def stCard (q : Nat) : Nat := coreCard q + (coreCard q + coreCard q)

private def stToSum {q : Nat} : St q → CoreSt q ⊕ (CoreSt q ⊕ CoreSt q)
  | .main s => .inl s
  | .bounceL s => .inr (.inl s)
  | .bounceR s => .inr (.inr s)

private def sumToSt {q : Nat} : CoreSt q ⊕ (CoreSt q ⊕ CoreSt q) → St q
  | .inl s => .main s
  | .inr (.inl s) => .bounceL s
  | .inr (.inr s) => .bounceR s

private def stBij (q : Nat) (hq : 0 < q) : FinBij (St q) (stCard q) :=
  let C := coreBij q hq
  let B := FinBij.sum C (FinBij.sum C C)
  { enc := fun s => B.enc (stToSum s)
    dec := fun i => sumToSt (B.dec i)
    dec_enc := fun s => by rw [B.dec_enc]; cases s <;> rfl
    enc_dec := fun i => by
      have h : stToSum (sumToSt (B.dec i)) = B.dec i := by
        rcases B.dec i with s | s | s <;> rfl
      rw [h]; exact B.enc_dec i }

private theorem stBij_init_zero (q : Nat) (hq : 0 < q) :
    (stBij q hq).enc (.main .initClear) = ⟨0, by unfold stCard coreCard; omega⟩ := by
  rfl

private def stayAct {q : Nat} (cell : Cell) (next : CoreSt q) : Option (St q × Cell × Dir) :=
  match cell with
  | .lend => some (.bounceL next, .lend, .R)
  | .rend => some (.bounceR next, .rend, .L)
  | .work a => some (.bounceR next, .work a, .L)

private def sipserMachine {q : Nat} (hq : 0 < q) (M : Machine q) : GMachine (St q) where
  δ s cell :=
    match s with
    | .bounceL next => some (.main next, cell, .L)
    | .bounceR next => some (.main next, cell, .R)
    | .main cs =>
      match cs with
      | .initClear =>
        match cell with
        | .work _ => some (.main .initClear, .work 0, .R)
        | .rend => some (.main .initRewind, .rend, .L)
        | .lend => some (.main .initClear, .lend, .R)
      | .initRewind =>
        match cell with
        | .work a => some (.main .initRewind, .work a, .L)
        | .lend => stayAct .lend (.checkRoot ⟨0, hq⟩)
        | .rend => some (.main .initRewind, .rend, .L)
      | .checkRoot st =>
        if isHaltingCell M st cell then stayAct cell (.dfsVisit st)
        else stayAct cell (.nextCfg st)
      | .dfsVisit st =>
        if st.val = 0 then
          match cell with
          | .work 1 => some (.main .uCheckLend, .work 1, .L)
          | _ => stayAct cell (.dfsChild st ⟨0, by omega⟩)
        else
          stayAct cell (.dfsChild st ⟨0, by omega⟩)
      | .uCheckLend =>
        match cell with
        | .lend => some (.main .uScanOnes, .lend, .R)
        | _ => some (.main (.dfsChild ⟨0, hq⟩ ⟨0, by omega⟩), cell, .R)
      | .uScanOnes =>
        match cell with
        | .work 1 => some (.main .uScanOnes1, .work 1, .R)
        | _ => some (.main .uRewind, cell, .L)
      | .uScanOnes1 =>
        match cell with
        | .work 1 => some (.main .uScanOnes1, .work 1, .R)
        | .work 0 => some (.main .uExpectZero2, .work 0, .R)
        | .rend => some (.main .uRewind, .rend, .L)
        | .lend => some (.main .uRewind, .lend, .R)
      | .uExpectZero2 =>
        match cell with
        | .work 0 => some (.main .uExpectRend, .work 0, .R)
        | .work 1 => some (.main .uRewind, .work 1, .L)
        | .rend => some (.main .uRewind, .rend, .L)
        | .lend => some (.main .uRewind, .lend, .R)
      | .uExpectRend =>
        match cell with
        | .rend => some (.main .loopForever, .rend, .L)
        | .work a => some (.main .uRewind, .work a, .L)
        | .lend => some (.main .uRewind, .lend, .R)
      | .uRewind =>
        match cell with
        | .work a => some (.main .uRewind, .work a, .L)
        | .lend => some (.main (.dfsChild ⟨0, hq⟩ ⟨0, by omega⟩), .lend, .R)
        | .rend => some (.main .uRewind, .rend, .L)
      | .dfsChild st k =>
        if hk : k.val < 4 * q then
          let kf : Fin (4 * q) := ⟨k.val, hk⟩
          let (dir, _, _) := decodeChild kf
          match dir, cell with
          | .L, .lend => stayAct .lend (.dfsChild st ⟨k.val + 1, by omega⟩)
          | .R, .rend => stayAct .rend (.dfsChild st ⟨k.val + 1, by omega⟩)
          | .L, _ => some (.main (.dfsTestPred st kf), cell, .L)
          | .R, _ => some (.main (.dfsTestPred st kf), cell, .R)
        else
          if isHaltingCell M st cell then
            stayAct cell (.nextCfg st)
          else
            match M.δ st cell with
            | some (stP, w, d) =>
              let oldB : Fin 2 := match cell with | .work a => a | _ => 0
              let idx := encodeChild (oppDir d) st oldB
              some (.main (.dfsChild stP ⟨idx.val + 1, by omega⟩), w, d)
            | none => stayAct cell (.nextCfg st)
      | .dfsTestPred st kf =>
        let (dir, qp, oldB) := decodeChild kf
        let nextK : Fin (4 * q + 1) := ⟨kf.val + 1, by omega⟩
        match cell with
        | .lend =>
          if dir = .L ∧ oldB = 0 ∧ M.δ qp .lend = some (st, .lend, .R) then
            stayAct .lend (.dfsVisit qp)
          else
            some (.main (.dfsChild st nextK), .lend, .R)
        | .rend =>
          if dir = .R ∧ oldB = 0 ∧ M.δ qp .rend = some (st, .rend, .L) then
            stayAct .rend (.dfsVisit qp)
          else
            some (.main (.dfsChild st nextK), .rend, .L)
        | .work curB =>
          if M.δ qp (.work oldB) = some (st, .work curB, (oppDir dir)) then
            some (.bounceR (.dfsVisit qp), .work oldB, .L)
          else
            some (.main (.dfsChild st nextK), .work curB, (oppDir dir))
      | .nextCfg st =>
        if hst : st.val + 1 < q then
          stayAct cell (.checkRoot ⟨st.val + 1, hst⟩)
        else
          match cell with
          | .rend => some (.main .incTape, .rend, .L)
          | _ => some (.main (.checkRoot ⟨0, hq⟩), cell, .R)
      | .incTape =>
        match cell with
        | .work 1 => some (.main .incTape, .work 0, .L)
        | .work 0 => some (.main .rewindToLend, .work 1, .L)
        | .lend => none
        | .rend => some (.main .incTape, .rend, .L)
      | .rewindToLend =>
        match cell with
        | .work a => some (.main .rewindToLend, .work a, .L)
        | .lend => stayAct .lend (.checkRoot ⟨0, hq⟩)
        | .rend => some (.main .rewindToLend, .rend, .L)
      | .loopForever =>
        match cell with
        | .lend => some (.main .loopForever, .lend, .R)
        | .rend => some (.main .loopForever, .rend, .L)
        | .work a => some (.main .loopForever, .work a, .L)


/-! ## Section 5: Subroutine lemmas (stay, loop, init, unary check) -/

private theorem list_set_eq_self {α : Type} (l : List α) (i : Nat) (x : α)
    (h : l[i]? = some x) : l.set i x = l := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero => simp at h; subst h; rfl
    | succ j => simp only [List.getElem?_cons_succ] at h; simp [List.set, ih j h]

private theorem gread_eq_read {q : Nat} (s : St q) (st : Fin q) (hd : Nat) (t : List (Fin 2)) :
    gread ⟨s, hd, t⟩ = read (⟨st, hd, t⟩ : Config q) := rfl

private theorem bounceL_step {q : Nat} {hq : 0 < q} {M : Machine q}
    (s' : CoreSt q) (hd : Nat) (t : List (Fin 2)) (hhd : 1 ≤ hd) (_hle : hd ≤ t.length + 1) :
    gstep (sipserMachine hq M) ⟨.bounceL s', hd, t⟩ = some ⟨.main s', hd - 1, t⟩ := by
  unfold gstep
  simp only [sipserMachine]
  have hne : hd ≠ 0 := by omega
  cases hr : gread (⟨.bounceL s', hd, t⟩ : GConfig (St q)) with
  | lend =>
    simp only [gread, hne, ↓reduceIte] at hr
    cases hg : t[hd - 1]? <;> simp [hg] at hr
  | rend => simp [hne]
  | work a =>
    have hget : t[hd - 1]? = some a := by
      simp only [gread, hne, ↓reduceIte] at hr
      cases hg : t[hd - 1]? with
      | none => simp [hg] at hr
      | some b => simp [hg] at hr; subst hr; rfl
    simp [hne, list_set_eq_self t (hd - 1) a hget]

private theorem bounceR_step {q : Nat} {hq : 0 < q} {M : Machine q}
    (s' : CoreSt q) (hd : Nat) (t : List (Fin 2)) (hle : hd ≤ t.length) :
    gstep (sipserMachine hq M) ⟨.bounceR s', hd, t⟩ = some ⟨.main s', hd + 1, t⟩ := by
  unfold gstep
  simp only [sipserMachine]
  cases hr : gread (⟨.bounceR s', hd, t⟩ : GConfig (St q)) with
  | lend => simp [hle]
  | rend =>
    simp only [gread] at hr
    by_cases h0 : hd = 0
    · simp [h0] at hr
    · simp only [h0, ↓reduceIte] at hr
      have hlt : hd - 1 < t.length := by omega
      rw [List.getElem?_eq_getElem hlt] at hr
      cases hr
  | work a =>
    have hget : t[hd - 1]? = some a := by
      simp only [gread] at hr
      by_cases h0 : hd = 0
      · simp [h0] at hr
      · simp only [h0, ↓reduceIte] at hr
        cases hg : t[hd - 1]? with
        | none => simp [hg] at hr
        | some b => simp [hg] at hr; subst hr; rfl
    simp [hle, list_set_eq_self t (hd - 1) a hget]

private theorem stay_reaches {q : Nat} {hq : 0 < q} {M : Machine q}
    {s s' : CoreSt q} {hd : Nat} {t : List (Fin 2)}
    (htlen : 1 ≤ t.length) (hhd : hd ≤ t.length + 1)
    (hδ : (sipserMachine hq M).δ (.main s) (gread (⟨.main s, hd, t⟩ : GConfig (St q))) =
          stayAct (gread (⟨.main s, hd, t⟩ : GConfig (St q))) s') :
    GReaches (sipserMachine hq M) ⟨.main s, hd, t⟩ ⟨.main s', hd, t⟩ := by
  have h1 : gstep (sipserMachine hq M) ⟨.main s, hd, t⟩ =
      match gread (⟨.main s, hd, t⟩ : GConfig (St q)) with
      | .lend => some ⟨.bounceL s', 1, t⟩
      | .rend => some ⟨.bounceR s', hd - 1, t⟩
      | .work _ => some ⟨.bounceR s', hd - 1, t⟩ := by
    unfold gstep
    rw [hδ]
    cases hr : gread (⟨.main s, hd, t⟩ : GConfig (St q)) with
    | lend =>
      have h0 : hd = 0 := by
        simp only [gread] at hr
        split at hr
        · assumption
        · cases hg : t[hd - 1]? <;> simp [hg] at hr
      simp [stayAct, h0]
    | rend =>
      have hne : hd ≠ 0 := by
        simp only [gread] at hr
        split at hr
        · cases hr
        · assumption
      simp [stayAct, hne]
    | work a =>
      have hne : hd ≠ 0 := by
        simp only [gread] at hr
        split at hr
        · cases hr
        · assumption
      have hget : t[hd - 1]? = some a := by
        simp only [gread, hne, ↓reduceIte] at hr
        cases hg : t[hd - 1]? with
        | none => simp [hg] at hr
        | some b => simp [hg] at hr; subst hr; rfl
      simp [stayAct, hne, list_set_eq_self t (hd - 1) a hget]
  cases hr : gread (⟨.main s, hd, t⟩ : GConfig (St q)) with
  | lend =>
    have h0 : hd = 0 := by
      simp only [gread] at hr
      split at hr
      · assumption
      · cases hg : t[hd - 1]? <;> simp [hg] at hr
    rw [hr] at h1
    refine (GReaches.step h1).trans ?_
    have h2 := bounceL_step (hq := hq) (M := M) s' 1 t (by omega) (by omega)
    rw [h0]; exact GReaches.step h2
  | rend =>
    have hne : hd ≠ 0 := by
      simp only [gread] at hr; split at hr
      · cases hr
      · assumption
    rw [hr] at h1
    refine (GReaches.step h1).trans ?_
    have h2 := bounceR_step (hq := hq) (M := M) s' (hd - 1) t (by omega)
    have heq : hd - 1 + 1 = hd := by omega
    rw [heq] at h2; exact GReaches.step h2
  | work a =>
    have hne : hd ≠ 0 := by
      simp only [gread] at hr; split at hr
      · cases hr
      · assumption
    rw [hr] at h1
    refine (GReaches.step h1).trans ?_
    have h2 := bounceR_step (hq := hq) (M := M) s' (hd - 1) t (by omega)
    have heq : hd - 1 + 1 = hd := by omega
    rw [heq] at h2; exact GReaches.step h2

private theorem loopForever_step {q : Nat} {hq : 0 < q} {M : Machine q}
    (c : GConfig (St q)) (hst : c.state = .main .loopForever) :
    ∃ c', gstep (sipserMachine hq M) c = some c' ∧ c'.state = .main .loopForever := by
  unfold gstep
  rw [hst]
  cases hr : gread c with
  | lend =>
    have h0 : c.head = 0 := by
      simp only [gread] at hr; split at hr
      · assumption
      · cases hg : c.tape[c.head - 1]? <;> simp [hg] at hr
    exact ⟨⟨.main .loopForever, 1, c.tape⟩, by simp [sipserMachine, h0], rfl⟩
  | rend =>
    have hne : c.head ≠ 0 := by
      simp only [gread] at hr; split at hr
      · cases hr
      · assumption
    exact ⟨⟨.main .loopForever, c.head - 1, c.tape⟩, by simp [sipserMachine, hne], rfl⟩
  | work a =>
    have hne : c.head ≠ 0 := by
      simp only [gread] at hr; split at hr
      · cases hr
      · assumption
    exact ⟨⟨.main .loopForever, c.head - 1, c.tape.set (c.head - 1) a⟩,
           by simp [sipserMachine, hne], rfl⟩

private theorem loopForever_never_halts {q : Nat} {hq : 0 < q} {M : Machine q}
    (hd : Nat) (t : List (Fin 2)) :
    ¬ GHalts (sipserMachine hq M) ⟨.main .loopForever, hd, t⟩ := by
  have hall : ∀ k (c : GConfig (St q)), c.state = .main .loopForever →
      ∃ d, grun (sipserMachine hq M) k c = some d ∧ d.state = .main .loopForever := by
    intro k
    induction k with
    | zero => intro c hc; exact ⟨c, rfl, hc⟩
    | succ k ih =>
      intro c hc
      obtain ⟨c', hs, hc'⟩ := loopForever_step (hq := hq) (M := M) c hc
      obtain ⟨d, hr, hd'⟩ := ih c' hc'
      exact ⟨d, by simp [grun, hs, hr], hd'⟩
  intro ⟨k, c', hr, hnone⟩
  obtain ⟨d, hrd, hdst⟩ := hall k ⟨.main .loopForever, hd, t⟩ rfl
  rw [hr] at hrd; cases hrd
  obtain ⟨c'', hs, _⟩ := loopForever_step (hq := hq) (M := M) c' hdst
  rw [hnone] at hs; cases hs

private theorem initClear_loop {q : Nat} {hq : 0 < q} {M : Machine q}
    (t : List (Fin 2)) (i : Nat) (hi : i ≤ t.length) :
    GReaches (sipserMachine hq M)
      ⟨.main .initClear, i + 1, List.replicate i 0 ++ t.drop i⟩
      ⟨.main .initClear, t.length + 1, List.replicate t.length 0⟩ := by
  have hgen : ∀ r, ∀ i, i + r = t.length →
      GReaches (sipserMachine hq M)
        ⟨.main .initClear, i + 1, List.replicate i 0 ++ t.drop i⟩
        ⟨.main .initClear, t.length + 1, List.replicate t.length 0⟩ := by
    intro r
    induction r with
    | zero =>
      intro i heq
      have hi' : i = t.length := by omega
      subst hi'
      simp [List.drop_length]
      exact GReaches.refl _
    | succ r ih =>
      intro i heq
      have hlt : i < t.length := by omega
      let tp := List.replicate i (0 : Fin 2) ++ t.drop i
      have htlen : tp.length = t.length := by simp [tp]; omega
      have hget : tp[i]? = some (t[i]'hlt) := by
        simp only [tp]
        rw [List.getElem?_append_right (by simp)]
        simp [hlt]
      have hread : gread (⟨.main .initClear, i + 1, tp⟩ : GConfig (St q)) = .work (t[i]'hlt) := by
        simp [gread, hget]
      have hset : tp.set i 0 = List.replicate (i + 1) 0 ++ t.drop (i + 1) := by
        apply List.ext_getElem
        · simp [tp]; omega
        · intro j hj1 hj2
          simp only [List.getElem_set]
          by_cases hji : i = j
          · subst hji
            simp only [↓reduceIte]
            rw [List.getElem_append_left (by simp)]
            simp
          · simp only [hji, ↓reduceIte]
            by_cases hlti : j < i
            · rw [List.getElem_append_left (by simp [hlti]),
                  List.getElem_append_left (by simp; omega)]
              simp
            · have hgt : i + 1 ≤ j := by omega
              rw [List.getElem_append_right (by simp; omega),
                  List.getElem_append_right (by simp; omega)]
              simp only [List.length_replicate, List.getElem_drop]
              congr 1; omega
      have hstep : gstep (sipserMachine hq M) ⟨.main .initClear, i + 1, tp⟩ =
          some ⟨.main .initClear, (i + 1) + 1, List.replicate (i + 1) 0 ++ t.drop (i + 1)⟩ := by
        unfold gstep
        rw [hread]
        simp [sipserMachine, hset, htlen]
        omega
      exact (GReaches.step hstep).trans (ih (i + 1) (by omega))
  exact hgen (t.length - i) i (by omega)

private theorem rewind_loop {q : Nat} {hq : 0 < q} {M : Machine q}
    (st : CoreSt q) (hst : ∀ a : Fin 2, (sipserMachine hq M).δ (.main st) (.work a) = some (.main st, .work a, .L))
    (t : List (Fin 2)) (hd : Nat) (hhd : hd ≤ t.length) :
    GReaches (sipserMachine hq M) ⟨.main st, hd, t⟩ ⟨.main st, 0, t⟩ := by
  induction hd with
  | zero => exact GReaches.refl _
  | succ k ih =>
    have hlt : k < t.length := by omega
    have hget : t[k]? = some (t[k]'hlt) := List.getElem?_eq_getElem hlt
    have hread : gread (⟨.main st, k + 1, t⟩ : GConfig (St q)) = .work (t[k]'hlt) := by
      simp [gread, hget]
    have hstep : gstep (sipserMachine hq M) ⟨.main st, k + 1, t⟩ = some ⟨.main st, k, t⟩ := by
      unfold gstep
      rw [hread, hst]
      simp [list_set_eq_self t k (t[k]'hlt) hget]
    exact (GReaches.step hstep).trans (ih (by omega))

private theorem init_reaches {q : Nat} {hq : 0 < q} {M : Machine q} (n : Nat) (hn : 1 ≤ n) :
    GReaches (sipserMachine hq M)
      ⟨.main .initClear, 1, List.replicate n 1 ++ [0, 0]⟩
      ⟨.main (.checkRoot ⟨0, hq⟩), 0, List.replicate (n + 2) 0⟩ := by
  let t0 := List.replicate n (1 : Fin 2) ++ [0, 0]
  have ht0len : t0.length = n + 2 := by simp [t0]
  have h1 := initClear_loop (hq := hq) (M := M) t0 0 (by omega)
  simp only [List.replicate_zero, List.nil_append, List.drop_zero, ht0len] at h1
  have hrend : gread (⟨.main .initClear, n + 2 + 1, List.replicate (n + 2) 0⟩ : GConfig (St q)) = .rend := by
    simp [gread]
  have h2 : gstep (sipserMachine hq M) ⟨.main .initClear, n + 2 + 1, List.replicate (n + 2) 0⟩ =
      some ⟨.main .initRewind, n + 2, List.replicate (n + 2) 0⟩ := by
    unfold gstep; rw [hrend]; simp [sipserMachine]
  have h3 := rewind_loop (hq := hq) (M := M) .initRewind (fun _ => rfl)
    (List.replicate (n + 2) 0) (n + 2) (by simp)
  have h4 := stay_reaches (hq := hq) (M := M)
    (s := .initRewind) (s' := .checkRoot ⟨0, hq⟩) (hd := 0) (t := List.replicate (n + 2) 0)
    (by simp) (by simp) (by simp [gread, sipserMachine])
  exact h1.trans ((GReaches.step h2).trans (h3.trans h4))

private theorem uRewind_reaches {q : Nat} {hq : 0 < q} {M : Machine q}
    (t : List (Fin 2)) (_htlen : 1 ≤ t.length) (hd : Nat) (hhd : hd ≤ t.length) :
    GReaches (sipserMachine hq M) ⟨.main .uRewind, hd, t⟩
      ⟨.main (.dfsChild ⟨0, hq⟩ ⟨0, by omega⟩), 1, t⟩ := by
  have h1 := rewind_loop (hq := hq) (M := M) .uRewind (fun _ => rfl) t hd hhd
  have h2 : gstep (sipserMachine hq M) ⟨.main .uRewind, 0, t⟩ =
      some ⟨.main (.dfsChild ⟨0, hq⟩ ⟨0, by omega⟩), 1, t⟩ := by
    unfold gstep; simp [gread, sipserMachine]
  exact h1.trans (GReaches.step h2)

private theorem uScanOnes1_reaches {q : Nat} {hq : 0 < q} {M : Machine q}
    (n : Nat) (hn : 1 ≤ n) (t : List (Fin 2)) (htlen : t.length = n + 2)
    (i : Nat) (hi1 : 1 ≤ i) (hile : i ≤ n + 2)
    (hpref : ∀ j < i, t[j]? = some 1) :
    (t = List.replicate n 1 ++ [0, 0] →
      ∃ hd' tp', GReaches (sipserMachine hq M) ⟨.main .uScanOnes1, i + 1, t⟩ ⟨.main .loopForever, hd', tp'⟩) ∧
    (t ≠ List.replicate n 1 ++ [0, 0] →
      GReaches (sipserMachine hq M) ⟨.main .uScanOnes1, i + 1, t⟩ ⟨.main (.dfsChild ⟨0, hq⟩ ⟨0, by omega⟩), 1, t⟩) := by
  have hgen : ∀ r, ∀ i, i + r = n + 2 → 1 ≤ i → (∀ j < i, t[j]? = some 1) →
      (t = List.replicate n 1 ++ [0, 0] →
        ∃ hd' tp', GReaches (sipserMachine hq M) ⟨.main .uScanOnes1, i + 1, t⟩ ⟨.main .loopForever, hd', tp'⟩) ∧
      (t ≠ List.replicate n 1 ++ [0, 0] →
        GReaches (sipserMachine hq M) ⟨.main .uScanOnes1, i + 1, t⟩ ⟨.main (.dfsChild ⟨0, hq⟩ ⟨0, by omega⟩), 1, t⟩) := by
    intro r
    induction r with
    | zero =>
      intro i heq hi1 hpref
      have hi : i = n + 2 := by omega
      subst hi
      have hne : t ≠ List.replicate n 1 ++ [0, 0] := by
        intro hEq
        have h1 := hpref n (by omega)
        rw [hEq, List.getElem?_append_right (by simp)] at h1
        simp at h1
      constructor
      · intro hEq; exact absurd hEq hne
      · intro _
        have hrend : gread (⟨.main .uScanOnes1, n + 2 + 1, t⟩ : GConfig (St q)) = .rend := by
          simp [gread, List.getElem?_eq_none (by omega : t.length ≤ n + 2)]
        have hs : gstep (sipserMachine hq M) ⟨.main .uScanOnes1, n + 2 + 1, t⟩ =
            some ⟨.main .uRewind, n + 2, t⟩ := by
          unfold gstep; rw [hrend]; simp [sipserMachine]
        exact (GReaches.step hs).trans (uRewind_reaches t (by omega) (n + 2) (by omega))
    | succ r ih =>
      intro i heq hi1 hpref
      have hlt : i < t.length := by omega
      have hget : t[i]? = some (t[i]'hlt) := List.getElem?_eq_getElem hlt
      have hread : gread (⟨.main .uScanOnes1, i + 1, t⟩ : GConfig (St q)) = .work (t[i]'hlt) := by
        simp [gread, hget]
      rcases (show (t[i]'hlt) = 0 ∨ (t[i]'hlt) = 1 by
        rcases t[i]'hlt with ⟨v, hv⟩; cases v with | zero => exact Or.inl rfl | succ v' => cases v' with | zero => exact Or.inr rfl | succ _ => omega) with h0 | h1
      · -- Read 0 at index i: move right to uExpectZero2 at i + 2
        have hs1 : gstep (sipserMachine hq M) ⟨.main .uScanOnes1, i + 1, t⟩ =
            some ⟨.main .uExpectZero2, i + 2, t⟩ := by
          unfold gstep; rw [hread, h0]
          simp [sipserMachine, list_set_eq_self t i 0 (by rw [hget, h0]), htlen]
          omega
        by_cases hlen2 : i + 1 < t.length
        · have hget2 : t[i + 1]? = some (t[i + 1]'hlen2) := List.getElem?_eq_getElem hlen2
          have hread2 : gread (⟨.main .uExpectZero2, i + 2, t⟩ : GConfig (St q)) = .work (t[i + 1]'hlen2) := by
            simp [gread, hget2]
          rcases (show (t[i + 1]'hlen2) = 0 ∨ (t[i + 1]'hlen2) = 1 by
            rcases t[i + 1]'hlen2 with ⟨v, hv⟩; cases v with | zero => exact Or.inl rfl | succ v' => cases v' with | zero => exact Or.inr rfl | succ _ => omega) with h0' | h1'
          · -- Read 0 at i + 1: move right to uExpectRend at i + 3
            have hs2 : gstep (sipserMachine hq M) ⟨.main .uExpectZero2, i + 2, t⟩ =
                some ⟨.main .uExpectRend, i + 3, t⟩ := by
              unfold gstep; rw [hread2, h0']
              simp [sipserMachine, list_set_eq_self t (i + 1) 0 (by rw [hget2, h0']), htlen]
              omega
            by_cases hEqn : i = n
            · -- i = n, so i + 3 = n + 3 = t.length + 1 => .rend => MATCH!
              have htEq : t = List.replicate n 1 ++ [0, 0] := by
                apply List.ext_getElem
                · simp [htlen]
                · intro j hj1 hj2
                  by_cases hjn : j < n
                  · have hp := hpref j (by omega)
                    rw [List.getElem?_eq_getElem hj1] at hp
                    have hval : t[j] = 1 := Option.some.inj hp
                    rw [hval, List.getElem_append_left (by simp [hjn])]; simp
                  · by_cases hjeq : j = n
                    · subst hjeq
                      rw [List.getElem_append_right (by simp)]; simp [← hEqn, h0]
                    · have hj1' : j = n + 1 := by omega
                      subst hj1'
                      rw [List.getElem_append_right (by simp)]; simp [← hEqn, h0']
              constructor
              · intro _
                have hrend : gread (⟨.main .uExpectRend, i + 3, t⟩ : GConfig (St q)) = .rend := by
                  simp [gread, List.getElem?_eq_none (by omega : t.length ≤ i + 2)]
                have hs3 : gstep (sipserMachine hq M) ⟨.main .uExpectRend, i + 3, t⟩ =
                    some ⟨.main .loopForever, i + 2, t⟩ := by
                  unfold gstep; rw [hrend]; simp [sipserMachine]
                exact ⟨i + 2, t, (GReaches.step hs1).trans ((GReaches.step hs2).trans (GReaches.step hs3))⟩
              · intro hne; exact absurd htEq hne
            · -- i < n, so i + 2 < t.length => .work at uExpectRend => rewind!
              have hlt3 : i + 2 < t.length := by omega
              have hget3 : t[i + 2]? = some (t[i + 2]'hlt3) := List.getElem?_eq_getElem hlt3
              have hread3 : gread (⟨.main .uExpectRend, i + 3, t⟩ : GConfig (St q)) = .work (t[i + 2]'hlt3) := by
                simp [gread, hget3]
              have hne : t ≠ List.replicate n 1 ++ [0, 0] := by
                intro hEq
                have : (List.replicate n (1 : Fin 2) ++ [0, 0])[i]? = some 1 := by
                  rw [List.getElem?_append_left (by simp; omega)]; rw [List.getElem?_replicate]; simp [show i < n by omega]
                rw [← hEq, hget, h0] at this; cases this
              constructor
              · intro hEq; exact absurd hEq hne
              · intro _
                have hs3 : gstep (sipserMachine hq M) ⟨.main .uExpectRend, i + 3, t⟩ =
                    some ⟨.main .uRewind, i + 2, t⟩ := by
                  unfold gstep; rw [hread3]
                  simp [sipserMachine, list_set_eq_self t (i + 2) (t[i + 2]'hlt3) hget3]
                exact (GReaches.step hs1).trans ((GReaches.step hs2).trans
                  ((GReaches.step hs3).trans (uRewind_reaches t (by omega) (i + 2) (by omega))))
          · -- Read 1 at i + 1 in uExpectZero2 => fail, move L to uRewind
            have hne : t ≠ List.replicate n 1 ++ [0, 0] := by
              intro hEq
              by_cases hlt_n : i < n
              · have : (List.replicate n (1 : Fin 2) ++ [0, 0])[i]? = some 1 := by
                  rw [List.getElem?_append_left (by simp [hlt_n])]; simp [hlt_n]
                rw [← hEq, hget, h0] at this; cases this
              · have hin : i = n := by omega
                have : (List.replicate n (1 : Fin 2) ++ [0, 0])[i + 1]? = some 0 := by
                  rw [hin, List.getElem?_append_right (by simp)]; simp
                rw [← hEq, hget2, h1'] at this; cases this
            constructor
            · intro hEq; exact absurd hEq hne
            · intro _
              have hs2 : gstep (sipserMachine hq M) ⟨.main .uExpectZero2, i + 2, t⟩ =
                  some ⟨.main .uRewind, i + 1, t⟩ := by
                unfold gstep; rw [hread2, h1']
                simp [sipserMachine, list_set_eq_self t (i + 1) 1 (by rw [hget2, h1'])]
              exact (GReaches.step hs1).trans ((GReaches.step hs2).trans
                (uRewind_reaches t (by omega) (i + 1) (by omega)))
        · -- i + 1 = t.length => uExpectZero2 reads .rend => fail, move L to uRewind
          have hi : i = n + 1 := by omega
          have hne : t ≠ List.replicate n 1 ++ [0, 0] := by
            intro hEq
            have hp := hpref n (by omega)
            rw [hEq, List.getElem?_append_right (by simp)] at hp; simp at hp
          constructor
          · intro hEq; exact absurd hEq hne
          · intro _
            have hrend : gread (⟨.main .uExpectZero2, i + 2, t⟩ : GConfig (St q)) = .rend := by
              simp [gread, List.getElem?_eq_none (by omega : t.length ≤ i + 1)]
            have hs2 : gstep (sipserMachine hq M) ⟨.main .uExpectZero2, i + 2, t⟩ =
                some ⟨.main .uRewind, i + 1, t⟩ := by
              unfold gstep; rw [hrend]; simp [sipserMachine]
            exact (GReaches.step hs1).trans ((GReaches.step hs2).trans
              (uRewind_reaches t (by omega) (i + 1) (by omega)))
      · -- Read 1 at index i: move right to i + 2, recurse!
        have hs1 : gstep (sipserMachine hq M) ⟨.main .uScanOnes1, i + 1, t⟩ =
            some ⟨.main .uScanOnes1, (i + 1) + 1, t⟩ := by
          unfold gstep; rw [hread, h1]
          simp [sipserMachine, list_set_eq_self t i 1 (by rw [hget, h1]), htlen]
          omega
        have hpref' : ∀ j < i + 1, t[j]? = some 1 := by
          intro j hj
          by_cases hlti : j < i
          · exact hpref j hlti
          · have hjeq : j = i := by omega
            subst hjeq; rw [hget, h1]
        have hrec := ih (i + 1) (by omega) (by omega) hpref'
        exact ⟨fun hEq => let ⟨hd', tp', hr⟩ := hrec.1 hEq; ⟨hd', tp', (GReaches.step hs1).trans hr⟩,
               fun hne => (GReaches.step hs1).trans (hrec.2 hne)⟩
  exact hgen (n + 2 - i) i (by omega) hi1 hpref

private theorem dfsVisit_reaches {q : Nat} {hq : 0 < q} {M : Machine q}
    (n : Nat) (hn : 1 ≤ n) (c : Config q) (hv : ValidCfg (n + 2) c) :
    (c = unaryInput q hq n →
      ∃ hd' tp', GReaches (sipserMachine hq M) ⟨.main (.dfsVisit c.state), c.head, c.tape⟩ ⟨.main .loopForever, hd', tp'⟩) ∧
    (c ≠ unaryInput q hq n →
      GReaches (sipserMachine hq M) ⟨.main (.dfsVisit c.state), c.head, c.tape⟩
        ⟨.main (.dfsChild c.state ⟨0, by omega⟩), c.head, c.tape⟩) := by
  by_cases hst0 : c.state.val = 0
  · have hstEq : c.state = ⟨0, hq⟩ := Fin.ext hst0
    cases hr : gread (⟨.main (.dfsVisit c.state), c.head, c.tape⟩ : GConfig (St q)) with
    | work a =>
      rcases (show a = 0 ∨ a = 1 by
        rcases a with ⟨v, hv'⟩; cases v with | zero => exact Or.inl rfl | succ v' => cases v' with | zero => exact Or.inr rfl | succ _ => omega) with rfl | rfl
      · -- read = .work 0, so c ≠ unaryInput (which reads .work 1 at head 1 since n ≥ 1)
        have hne : c ≠ unaryInput q hq n := by
          intro hEq
          have hr' : read c = .work 0 := hr
          rw [hEq] at hr'
          have hget : (List.replicate n (1 : Fin 2) ++ [0, 0])[0]? = some 1 := by
            rw [List.getElem?_append_left (by simp; omega)]; rw [List.getElem?_replicate]; simp [show 0 < n by omega]
          simp only [unaryInput, read, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, hget] at hr'; cases hr'
        exact ⟨fun hEq => absurd hEq hne, fun _ =>
          stay_reaches (by rw [hv.1]; omega) (by rw [hv.1]; exact hv.2)
            (by rw [hr]; simp [sipserMachine, hst0])⟩
      · -- read = .work 1: move L to uCheckLend
        have hw := (read_eq_work_iff c hv 1).mp hr
        have hs1 : gstep (sipserMachine hq M) ⟨.main (.dfsVisit c.state), c.head, c.tape⟩ =
            some ⟨.main .uCheckLend, c.head - 1, c.tape⟩ := by
          unfold gstep; rw [hr]
          simp [sipserMachine, hst0, show c.head ≠ 0 by omega,
                list_set_eq_self c.tape (c.head - 1) 1 hw.2.2]
        by_cases hh1 : c.head = 1
        · -- c.head = 1: uCheckLend sees .lend, moves R to uScanOnes at head 1
          have hs2 : gstep (sipserMachine hq M) ⟨.main .uCheckLend, c.head - 1, c.tape⟩ =
              some ⟨.main .uScanOnes, 1, c.tape⟩ := by
            unfold gstep; simp [hh1, gread, sipserMachine]
          have hget0 : c.tape[0]? = some 1 := by have h := hw.2.2; rw [hh1] at h; exact h
          have hread1 : gread (⟨.main .uScanOnes, 1, c.tape⟩ : GConfig (St q)) = .work 1 := by
            simp [gread, hget0]
          have hs3 : gstep (sipserMachine hq M) ⟨.main .uScanOnes, 1, c.tape⟩ =
              some ⟨.main .uScanOnes1, 2, c.tape⟩ := by
            unfold gstep; rw [hread1]
            simp [sipserMachine, list_set_eq_self c.tape 0 1 hget0, hv.1]
          have hpref1 : ∀ j < 1, c.tape[j]? = some 1 := by
            intro j hj; cases j with | zero => exact hget0 | succ _ => omega
          have hscan := uScanOnes1_reaches (hq := hq) (M := M) n hn c.tape hv.1 1 (by omega) (by omega) hpref1
          constructor
          · intro hEq
            have htEq : c.tape = List.replicate n 1 ++ [0, 0] := by rw [hEq]; rfl
            obtain ⟨hd', tp', hre⟩ := hscan.1 htEq
            exact ⟨hd', tp', (GReaches.step hs1).trans ((GReaches.step hs2).trans ((GReaches.step hs3).trans hre))⟩
          · intro hne
            have htne : c.tape ≠ List.replicate n 1 ++ [0, 0] := by
              intro htEq; apply hne
              cases c; simp only [unaryInput, Config.mk.injEq] at *
              exact ⟨hstEq, hh1, htEq⟩
            have hre := hscan.2 htne
            have htot := (GReaches.step hs1).trans ((GReaches.step hs2).trans ((GReaches.step hs3).trans hre))
            simpa [hstEq, hh1] using htot
        · -- c.head ≥ 2: uCheckLend sees .work, moves R back to dfsChild 0
          have hne : c ≠ unaryInput q hq n := by
            intro hEq; rw [hEq] at hh1; exact hh1 rfl
          have hlt2 : c.head - 2 < c.tape.length := by rw [hv.1]; omega
          have hget2 : c.tape[c.head - 2]? = some (c.tape[c.head - 2]'hlt2) := List.getElem?_eq_getElem hlt2
          have hread2 : gread (⟨.main .uCheckLend, c.head - 1, c.tape⟩ : GConfig (St q)) = .work (c.tape[c.head - 2]'hlt2) := by
            have hne1 : c.head - 1 ≠ 0 := by omega
            have hsub : c.head - 1 - 1 = c.head - 2 := by omega
            simp [gread, hne1, hsub, hget2]
          have hs2 : gstep (sipserMachine hq M) ⟨.main .uCheckLend, c.head - 1, c.tape⟩ =
              some ⟨.main (.dfsChild c.state ⟨0, by omega⟩), c.head, c.tape⟩ := by
            unfold gstep; rw [hread2]
            have hsub : c.head - 1 - 1 = c.head - 2 := by omega
            have hadd : c.head - 1 + 1 = c.head := by omega
            simp [sipserMachine, hsub, hadd, hstEq, hv.1,
                  list_set_eq_self c.tape (c.head - 2) (c.tape[c.head - 2]'hlt2) hget2]
            omega
          exact ⟨fun hEq => absurd hEq hne, fun _ => (GReaches.step hs1).trans (GReaches.step hs2)⟩
    | lend =>
      have hne : c ≠ unaryInput q hq n := by
        intro hEq; have : c.head = 0 := (read_eq_lend_iff c).mp hr; rw [hEq] at this; cases this
      exact ⟨fun hEq => absurd hEq hne, fun _ =>
        stay_reaches (by rw [hv.1]; omega) (by rw [hv.1]; exact hv.2)
          (by rw [hr]; simp [sipserMachine, hst0])⟩
    | rend =>
      have hne : c ≠ unaryInput q hq n := by
        intro hEq; have : c.head = n + 3 := (read_eq_rend_iff c hv).mp hr; rw [hEq] at this; simp [unaryInput] at this
      exact ⟨fun hEq => absurd hEq hne, fun _ =>
        stay_reaches (by rw [hv.1]; omega) (by rw [hv.1]; exact hv.2)
          (by rw [hr]; simp [sipserMachine, hst0])⟩
  · have hne : c ≠ unaryInput q hq n := by
      intro hEq; rw [hEq] at hst0; exact hst0 rfl
    exact ⟨fun hEq => absurd hEq hne, fun _ =>
      stay_reaches (by rw [hv.1]; omega) (by rw [hv.1]; exact hv.2)
        (by simp [sipserMachine, hst0])⟩


/-! ## Section 6: Predecessor characterization and Sipser backward DFS -/

private def predOf {q : Nat} (M : Machine q) (c : Config q) (kf : Fin (4 * q)) : Option (Config q) :=
  let (dir, qp, oldB) := decodeChild kf
  match dir with
  | .L =>
    if c.head = 0 then none
    else
      let hp := c.head - 1
      if hp = 0 then
        if oldB = 0 ∧ M.δ qp .lend = some (c.state, .lend, .R) then
          some ⟨qp, 0, c.tape⟩
        else none
      else
        match c.tape[hp - 1]? with
        | some curB =>
          if M.δ qp (.work oldB) = some (c.state, .work curB, .R) then
            some ⟨qp, hp, c.tape.set (hp - 1) oldB⟩
          else none
        | none => none
  | .R =>
    if c.tape.length < c.head then none
    else
      let hp := c.head + 1
      match c.tape[hp - 1]? with
      | some curB =>
        if M.δ qp (.work oldB) = some (c.state, .work curB, .L) then
          some ⟨qp, hp, c.tape.set (hp - 1) oldB⟩
        else none
      | none =>
        if oldB = 0 ∧ M.δ qp .rend = some (c.state, .rend, .L) then
          some ⟨qp, hp, c.tape⟩
        else none

private theorem list_set_set {α : Type} (l : List α) (i : Nat) (a b : α) :
    (l.set i a).set i b = l.set i b := by
  induction l generalizing i with
  | nil => rfl
  | cons x t ih =>
    cases i with
    | zero => rfl
    | succ j => simp [List.set, ih j]

private theorem list_getElem?_set_self {α : Type} (l : List α) (i : Nat) (a : α)
    (hi : i < l.length) : (l.set i a)[i]? = some a := by
  rw [List.getElem?_eq_getElem (by simp [hi])]
  simp

private theorem predOf_sound {q L : Nat} {M : Machine q} {c p : Config q} {kf : Fin (4 * q)}
    (hv : ValidCfg L c) (hp : predOf M c kf = some p) :
    ValidCfg L p ∧ step M p = some c ∧
      (∀ (hq : 0 < q),
        gstep (sipserMachine hq M) ⟨.main (.dfsChild p.state ⟨4 * q, by omega⟩), p.head, p.tape⟩ =
          some ⟨.main (.dfsChild c.state ⟨kf.val + 1, by omega⟩), c.head, c.tape⟩) := by
  unfold predOf at hp
  rcases hdec : decodeChild kf with ⟨dir, qp, oldB⟩
  rw [hdec] at hp
  have henc : encodeChild dir qp oldB = kf := by
    have h := encode_decodeChild kf
    rw [hdec] at h
    exact h
  cases dir with
  | L =>
    simp only at hp
    by_cases hc0 : c.head = 0
    · simp [hc0] at hp
    · simp only [hc0, ↓reduceIte] at hp
      by_cases hp0 : c.head - 1 = 0
      · simp only [hp0, ↓reduceIte] at hp
        by_cases hcond : oldB = 0 ∧ M.δ qp .lend = some (c.state, .lend, .R)
        · simp only [hcond, and_self, ↓reduceIte, Option.some.injEq] at hp
          subst hp
          have hch1 : c.head = 1 := by omega
          have hread : read (⟨qp, 0, c.tape⟩ : Config q) = .lend := rfl
          have hstep : step M ⟨qp, 0, c.tape⟩ = some c := by
            unfold step; rw [hread, hcond.2]
            cases c; dsimp at hch1; simp [hch1]
          refine ⟨⟨hv.1, by dsimp; omega⟩, hstep, fun hq => ?_⟩
          unfold gstep
          have hgr : gread (⟨.main (.dfsChild qp ⟨4 * q, by omega⟩), 0, c.tape⟩ : GConfig (St q)) = .lend := rfl
          rw [hgr]
          have hnh : isHaltingCell M qp .lend = false := by simp [isHaltingCell, hcond.2]
          simp only [sipserMachine, Nat.lt_irrefl, ↓reduceDIte, hnh, Bool.false_eq_true, ↓reduceIte, hcond.2]
          have hidx : encodeChild (oppDir .R) qp 0 = kf := by
            simpa [oppDir, hcond.1] using henc
          simp [hidx, hch1]
        · simp [hcond] at hp
      · simp only [hp0, ↓reduceIte] at hp
        cases hget : c.tape[c.head - 1 - 1]? with
        | none => simp [hget] at hp
        | some curB =>
          simp only [hget] at hp
          by_cases hδ : M.δ qp (.work oldB) = some (c.state, .work curB, .R)
          · simp only [hδ, ↓reduceIte, Option.some.injEq] at hp
            subst hp
            have hlt : c.head - 1 - 1 < c.tape.length := by
              by_cases h : c.head - 1 - 1 < c.tape.length
              · exact h
              · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget; cases hget
            have hget' : (c.tape.set (c.head - 1 - 1) oldB)[c.head - 1 - 1]? = some oldB :=
              list_getElem?_set_self c.tape (c.head - 1 - 1) oldB hlt
            have hread : read (⟨qp, c.head - 1, c.tape.set (c.head - 1 - 1) oldB⟩ : Config q) = .work oldB := by
              simp [read, hp0, hget']
            have hset_back : (c.tape.set (c.head - 1 - 1) oldB).set (c.head - 1 - 1) curB = c.tape := by
              rw [list_set_set, list_set_eq_self c.tape (c.head - 1 - 1) curB hget]
            have hle : c.head - 1 ≤ (c.tape.set (c.head - 1 - 1) oldB).length := by simp; omega
            have hadd : c.head - 1 + 1 = c.head := by omega
            have hstep : step M ⟨qp, c.head - 1, c.tape.set (c.head - 1 - 1) oldB⟩ = some c := by
              unfold step; rw [hread, hδ]
              cases c; dsimp at hle hset_back hadd; simp only [List.length_set] at hle; simp [hset_back, hadd]; omega
            refine ⟨⟨by simp [hv.1], by have := hv.2; dsimp; omega⟩, hstep, fun hq => ?_⟩
            unfold gstep
            have hgr : gread (⟨.main (.dfsChild qp ⟨4 * q, by omega⟩), c.head - 1, c.tape.set (c.head - 1 - 1) oldB⟩ : GConfig (St q)) = .work oldB := hread
            rw [hgr]
            have hnh : isHaltingCell M qp (.work oldB) = false := by simp [isHaltingCell, hδ]
            simp only [sipserMachine, Nat.lt_irrefl, ↓reduceDIte, hnh, Bool.false_eq_true, ↓reduceIte, hδ]
            have hidx : encodeChild (oppDir .R) qp oldB = kf := by simpa [oppDir] using henc
            simp [hidx, hset_back, hadd]; omega
          · simp [hδ] at hp
  | R =>
    simp only at hp
    by_cases hgt : c.tape.length < c.head
    · simp [hgt] at hp
    · simp only [hgt, ↓reduceIte] at hp
      cases hget : c.tape[c.head + 1 - 1]? with
      | some curB =>
        simp only [hget] at hp
        by_cases hδ : M.δ qp (.work oldB) = some (c.state, .work curB, .L)
        · simp only [hδ, ↓reduceIte, Option.some.injEq] at hp
          subst hp
          have hlt : c.head < c.tape.length := by
            by_cases h : c.head < c.tape.length
            · exact h
            · have hsub : c.head + 1 - 1 = c.head := by omega
              rw [hsub, List.getElem?_eq_none (Nat.le_of_not_lt h)] at hget; cases hget
          have hsub : c.head + 1 - 1 = c.head := by omega
          rw [hsub] at hget
          have hget' : (c.tape.set c.head oldB)[c.head]? = some oldB :=
            list_getElem?_set_self c.tape c.head oldB hlt
          have hread : read (⟨qp, c.head + 1, c.tape.set c.head oldB⟩ : Config q) = .work oldB := by
            simp [read, hget']
          have hset_back : (c.tape.set c.head oldB).set c.head curB = c.tape := by
            rw [list_set_set, list_set_eq_self c.tape c.head curB hget]
          have hstep : step M ⟨qp, c.head + 1, c.tape.set c.head oldB⟩ = some c := by
            unfold step; rw [hread, hδ]
            cases c; simp [hset_back]
          refine ⟨⟨by simp [hv.1], by rw [hv.1] at hlt; dsimp; omega⟩, hstep, fun hq => ?_⟩
          unfold gstep
          dsimp only
          rw [hsub]
          have hgr : gread (⟨.main (.dfsChild qp ⟨4 * q, by omega⟩), c.head + 1, c.tape.set c.head oldB⟩ : GConfig (St q)) = .work oldB := hread
          rw [hgr]
          have hnh : isHaltingCell M qp (.work oldB) = false := by simp [isHaltingCell, hδ]
          simp only [sipserMachine, Nat.lt_irrefl, ↓reduceDIte, hnh, Bool.false_eq_true, ↓reduceIte, hδ]
          have hidx : encodeChild (oppDir .L) qp oldB = kf := by simpa [oppDir] using henc
          simp [hidx, hset_back]
        · simp [hδ] at hp
      | none =>
        simp only [hget] at hp
        by_cases hcond : oldB = 0 ∧ M.δ qp .rend = some (c.state, .rend, .L)
        · simp only [hcond, and_self, ↓reduceIte, Option.some.injEq] at hp
          subst hp
          have hge : c.tape.length ≤ c.head := by
            rw [List.getElem?_eq_none_iff] at hget; omega
          have hchL : c.head = L := by rw [hv.1] at hgt hge; omega
          have hsub : c.head + 1 - 1 = c.head := by omega
          rw [hsub] at hget
          have hread : read (⟨qp, c.head + 1, c.tape⟩ : Config q) = .rend := by
            simp [read, hget]
          have hstep : step M ⟨qp, c.head + 1, c.tape⟩ = some c := by
            unfold step; rw [hread, hcond.2]
            cases c; simp
          refine ⟨⟨hv.1, by dsimp; omega⟩, hstep, fun hq => ?_⟩
          unfold gstep
          have hgr : gread (⟨.main (.dfsChild qp ⟨4 * q, by omega⟩), c.head + 1, c.tape⟩ : GConfig (St q)) = .rend := hread
          rw [hgr]
          have hnh : isHaltingCell M qp .rend = false := by simp [isHaltingCell, hcond.2]
          simp only [sipserMachine, Nat.lt_irrefl, ↓reduceDIte, hnh, Bool.false_eq_true, ↓reduceIte, hcond.2]
          have hidx : encodeChild (oppDir .L) qp 0 = kf := by
            simpa [oppDir, hcond.1] using henc
          simp [hidx]
        · simp [hcond] at hp

private theorem predOf_complete {q L : Nat} {M : Machine q} {p c : Config q}
    (hvp : ValidCfg L p) (hs : step M p = some c) :
    ∃ kf : Fin (4 * q), predOf M c kf = some p := by
  unfold step at hs
  cases hδ : M.δ p.state (read p) with
  | none => simp [hδ] at hs
  | some v =>
    rcases v with ⟨q', s, d⟩
    simp only [hδ] at hs
    cases hr : read p with
    | lend =>
      have hp0 : p.head = 0 := (read_eq_lend_iff p).mp hr
      cases s <;> cases d <;> simp [hr, hp0] at hs
      subst hs
      refine ⟨encodeChild .L p.state 0, ?_⟩
      unfold predOf
      rw [decode_encodeChild]
      rw [hr] at hδ
      cases p; dsimp at hp0; simp [hp0, hδ]
    | rend =>
      have hpL : p.head = L + 1 := (read_eq_rend_iff p hvp).mp hr
      have hne0 : p.head ≠ 0 := by omega
      have hgt : ¬ (p.head ≤ p.tape.length) := by rw [hvp.1, hpL]; omega
      cases s <;> cases d <;> simp [hr, hne0, hgt] at hs
      subst hs
      refine ⟨encodeChild .R p.state 0, ?_⟩
      unfold predOf
      rw [decode_encodeChild]
      rw [hr] at hδ
      have hle : ¬ (p.tape.length < p.head - 1) := by rw [hvp.1, hpL]; omega
      have hget : p.tape[p.head - 1]? = none := by
        rw [List.getElem?_eq_none_iff, hvp.1, hpL]; omega
      have hadd : p.head - 1 + 1 = p.head := by omega
      cases p; simp [hle, hget, hδ, hadd]
    | work a =>
      have hw := (read_eq_work_iff p hvp a).mp hr
      have hne0 : p.head ≠ 0 := by omega
      have hle : p.head ≤ p.tape.length := by rw [hvp.1]; omega
      have hlt : p.head - 1 < p.tape.length := by rw [hvp.1]; omega
      cases s with
      | lend => simp [hr] at hs
      | rend => simp [hr] at hs
      | work b =>
        cases d with
        | L =>
          simp [hr, hne0] at hs
          subst hs
          refine ⟨encodeChild .R p.state a, ?_⟩
          unfold predOf
          rw [decode_encodeChild]
          rw [hr] at hδ
          have hnotgt : ¬ ((p.tape.set (p.head - 1) b).length < p.head - 1) := by simp; omega
          have hsub : p.head - 1 + 1 - 1 = p.head - 1 := by omega
          have hget' : (p.tape.set (p.head - 1) b)[p.head - 1]? = some b :=
            list_getElem?_set_self p.tape (p.head - 1) b hlt
          have hset_back : (p.tape.set (p.head - 1) b).set (p.head - 1) a = p.tape := by
            rw [list_set_set, list_set_eq_self p.tape (p.head - 1) a hw.2.2]
          have hadd : p.head - 1 + 1 = p.head := by omega
          cases p; dsimp at hle hget' hset_back hadd; simp [hget', hδ, hset_back, hadd]; omega
        | R =>
          simp [hr, hle] at hs
          subst hs
          refine ⟨encodeChild .L p.state a, ?_⟩
          unfold predOf
          rw [decode_encodeChild]
          rw [hr] at hδ
          have hget' : (p.tape.set (p.head - 1) b)[p.head - 1]? = some b :=
            list_getElem?_set_self p.tape (p.head - 1) b hlt
          have hset_back : (p.tape.set (p.head - 1) b).set (p.head - 1) a = p.tape := by
            rw [list_set_set, list_set_eq_self p.tape (p.head - 1) a hw.2.2]
          cases p; simp [hne0, hget', hδ, hset_back]

private theorem dfsChild_try {q L : Nat} {hq : 0 < q} {M : Machine q}
    (hL : 1 ≤ L) (c : Config q) (hv : ValidCfg L c) (kf : Fin (4 * q)) :
    (predOf M c kf = none →
      GReaches (sipserMachine hq M)
        ⟨.main (.dfsChild c.state ⟨kf.val, by omega⟩), c.head, c.tape⟩
        ⟨.main (.dfsChild c.state ⟨kf.val + 1, by omega⟩), c.head, c.tape⟩) ∧
    (∀ p, predOf M c kf = some p →
      GReaches (sipserMachine hq M)
        ⟨.main (.dfsChild c.state ⟨kf.val, by omega⟩), c.head, c.tape⟩
        ⟨.main (.dfsVisit p.state), p.head, p.tape⟩) := by
  have hklt : kf.val < 4 * q := kf.isLt
  rcases hdec : decodeChild kf with ⟨dir, qp, oldB⟩
  cases dir with
  | L =>
    by_cases hc0 : c.head = 0
    · -- At .lend, dir = .L => predOf = none, dfsChild stays and increments k
      have hpred : predOf M c kf = none := by simp [predOf, hdec, hc0]
      have hread : gread (⟨.main (.dfsChild c.state ⟨kf.val, by omega⟩), c.head, c.tape⟩ : GConfig (St q)) = .lend := by
        simp [gread, hc0]
      constructor
      · intro _
        exact stay_reaches (by rw [hv.1]; omega) (by rw [hv.1]; exact hv.2)
          (by rw [hread]; simp [sipserMachine, hklt, hdec])
      · intro p hp; rw [hpred] at hp; cases hp
    · -- c.head ≥ 1, dir = .L => step L to dfsTestPred at c.head - 1
      have hnotL : gread (⟨.main (.dfsChild c.state ⟨kf.val, by omega⟩), c.head, c.tape⟩ : GConfig (St q)) ≠ .lend := by
        intro h; exact hc0 ((read_eq_lend_iff c).mp h)
      have hs1 : gstep (sipserMachine hq M) ⟨.main (.dfsChild c.state ⟨kf.val, by omega⟩), c.head, c.tape⟩ =
          some ⟨.main (.dfsTestPred c.state kf), c.head - 1, c.tape⟩ := by
        unfold gstep
        cases hr : gread (⟨.main (.dfsChild c.state ⟨kf.val, by omega⟩), c.head, c.tape⟩ : GConfig (St q)) with
        | lend => exact absurd hr hnotL
        | rend => simp [sipserMachine, hklt, hdec, hc0]
        | work a =>
          have hw := (read_eq_work_iff c hv a).mp hr
          simp [sipserMachine, hklt, hdec, hc0, list_set_eq_self c.tape (c.head - 1) a hw.2.2]
      by_cases hp0 : c.head - 1 = 0
      · -- Test at .lend
        have hread2 : gread (⟨.main (.dfsTestPred c.state kf), c.head - 1, c.tape⟩ : GConfig (St q)) = .lend := by
          simp [gread, hp0]
        by_cases hcond : oldB = 0 ∧ M.δ qp .lend = some (c.state, .lend, .R)
        · have hpred : predOf M c kf = some ⟨qp, 0, c.tape⟩ := by
            simp [predOf, hdec, hc0, hp0, hcond]
          constructor
          · intro hnone; rw [hpred] at hnone; cases hnone
          · intro p hp
            rw [hpred] at hp; cases hp
            have hstay := stay_reaches (hq := hq) (M := M)
              (s := .dfsTestPred c.state kf) (s' := .dfsVisit qp) (hd := 0) (t := c.tape)
              (by rw [hv.1]; omega) (by omega)
              (by simp [gread, sipserMachine, hdec, hcond])
            rw [hp0] at hs1
            exact (GReaches.step hs1).trans hstay
        · have hpred : predOf M c kf = none := by
            simp [predOf, hdec, hc0, hp0, hcond]
          constructor
          · intro _
            have hs2 : gstep (sipserMachine hq M) ⟨.main (.dfsTestPred c.state kf), c.head - 1, c.tape⟩ =
                some ⟨.main (.dfsChild c.state ⟨kf.val + 1, by omega⟩), c.head, c.tape⟩ := by
              unfold gstep; rw [hread2]
              have hle : c.head - 1 ≤ c.tape.length := by omega
              have hadd : c.head - 1 + 1 = c.head := by omega
              simp [sipserMachine, hdec, hcond, hle, hadd]
            exact (GReaches.step hs1).trans (GReaches.step hs2)
          · intro p hp; rw [hpred] at hp; cases hp
      · -- Test at .work curB (since 1 ≤ c.head - 1 ≤ L)
        have hlt : c.head - 1 - 1 < c.tape.length := by have := hv.2; rw [hv.1]; omega
        have hget : c.tape[c.head - 1 - 1]? = some (c.tape[c.head - 1 - 1]'hlt) := List.getElem?_eq_getElem hlt
        let curB := c.tape[c.head - 1 - 1]'hlt
        have hread2 : gread (⟨.main (.dfsTestPred c.state kf), c.head - 1, c.tape⟩ : GConfig (St q)) = .work curB := by
          simp [gread, hp0, hget, curB]
        by_cases hδ : M.δ qp (.work oldB) = some (c.state, .work curB, .R)
        · have hpred : predOf M c kf = some ⟨qp, c.head - 1, c.tape.set (c.head - 1 - 1) oldB⟩ := by
            simp [predOf, hdec, hc0, hp0, hget, curB, hδ]
          constructor
          · intro hnone; rw [hpred] at hnone; cases hnone
          · intro p hp
            rw [hpred] at hp; cases hp
            have hs2 : gstep (sipserMachine hq M) ⟨.main (.dfsTestPred c.state kf), c.head - 1, c.tape⟩ =
                some ⟨.bounceR (.dfsVisit qp), c.head - 1 - 1, c.tape.set (c.head - 1 - 1) oldB⟩ := by
              unfold gstep; rw [hread2]
              simp [sipserMachine, hdec, oppDir, hδ, hp0]
            have hs3 := bounceR_step (hq := hq) (M := M) (.dfsVisit qp) (c.head - 1 - 1)
              (c.tape.set (c.head - 1 - 1) oldB) (by simp; omega)
            have hadd : c.head - 1 - 1 + 1 = c.head - 1 := by omega
            rw [hadd] at hs3
            exact (GReaches.step hs1).trans ((GReaches.step hs2).trans (GReaches.step hs3))
        · have hpred : predOf M c kf = none := by
            simp [predOf, hdec, hc0, hp0, hget, curB, hδ]
          constructor
          · intro _
            have hs2 : gstep (sipserMachine hq M) ⟨.main (.dfsTestPred c.state kf), c.head - 1, c.tape⟩ =
                some ⟨.main (.dfsChild c.state ⟨kf.val + 1, by omega⟩), c.head, c.tape⟩ := by
              unfold gstep; rw [hread2]
              have hle : c.head - 1 ≤ c.tape.length := by have := hv.2; rw [hv.1]; omega
              have hadd : c.head - 1 + 1 = c.head := by omega
              simp [sipserMachine, hdec, oppDir, hδ, hle, hadd,
                    list_set_eq_self c.tape (c.head - 1 - 1) curB hget]
            exact (GReaches.step hs1).trans (GReaches.step hs2)
          · intro p hp; rw [hpred] at hp; cases hp
  | R =>
    by_cases hgt : c.tape.length < c.head
    · -- At .rend, dir = .R => predOf = none, dfsChild stays and increments k
      have hpred : predOf M c kf = none := by simp [predOf, hdec, hgt]
      have hchL : c.head = L + 1 := by have := hv.2; rw [hv.1] at hgt; omega
      have hread : gread (⟨.main (.dfsChild c.state ⟨kf.val, by omega⟩), c.head, c.tape⟩ : GConfig (St q)) = .rend :=
        (read_eq_rend_iff c hv).mpr hchL
      constructor
      · intro _
        exact stay_reaches (by rw [hv.1]; omega) (by rw [hv.1]; exact hv.2)
          (by rw [hread]; simp [sipserMachine, hklt, hdec])
      · intro p hp; rw [hpred] at hp; cases hp
    · -- c.head ≤ L, dir = .R => step R to dfsTestPred at c.head + 1
      have hle : c.head ≤ c.tape.length := Nat.le_of_not_lt hgt
      have hnotR : gread (⟨.main (.dfsChild c.state ⟨kf.val, by omega⟩), c.head, c.tape⟩ : GConfig (St q)) ≠ .rend := by
        intro h; have := (read_eq_rend_iff c hv).mp h; rw [hv.1] at hle; omega
      have hs1 : gstep (sipserMachine hq M) ⟨.main (.dfsChild c.state ⟨kf.val, by omega⟩), c.head, c.tape⟩ =
          some ⟨.main (.dfsTestPred c.state kf), c.head + 1, c.tape⟩ := by
        unfold gstep
        cases hr : gread (⟨.main (.dfsChild c.state ⟨kf.val, by omega⟩), c.head, c.tape⟩ : GConfig (St q)) with
        | rend => exact absurd hr hnotR
        | lend => simp [sipserMachine, hklt, hdec, hle]
        | work a =>
          have hw := (read_eq_work_iff c hv a).mp hr
          simp [sipserMachine, hklt, hdec, hle, list_set_eq_self c.tape (c.head - 1) a hw.2.2]
      by_cases hlt : c.head < c.tape.length
      · -- c.head + 1 ≤ L => Test at .work curB
        have hget : c.tape[c.head]? = some (c.tape[c.head]'hlt) := List.getElem?_eq_getElem hlt
        let curB := c.tape[c.head]'hlt
        have hread2 : gread (⟨.main (.dfsTestPred c.state kf), c.head + 1, c.tape⟩ : GConfig (St q)) = .work curB := by
          simp [gread, hget, curB]
        by_cases hδ : M.δ qp (.work oldB) = some (c.state, .work curB, .L)
        · have hpred : predOf M c kf = some ⟨qp, c.head + 1, c.tape.set c.head oldB⟩ := by
            simp [predOf, hdec, hgt, hget, curB, hδ]
          constructor
          · intro hnone; rw [hpred] at hnone; cases hnone
          · intro p hp
            rw [hpred] at hp; cases hp
            have hs2 : gstep (sipserMachine hq M) ⟨.main (.dfsTestPred c.state kf), c.head + 1, c.tape⟩ =
                some ⟨.bounceR (.dfsVisit qp), c.head, c.tape.set c.head oldB⟩ := by
              unfold gstep; rw [hread2]
              simp [sipserMachine, hdec, oppDir, hδ]
            have hs3 := bounceR_step (hq := hq) (M := M) (.dfsVisit qp) c.head
              (c.tape.set c.head oldB) (by simp; omega)
            exact (GReaches.step hs1).trans ((GReaches.step hs2).trans (GReaches.step hs3))
        · have hpred : predOf M c kf = none := by
            simp [predOf, hdec, hgt, hget, curB, hδ]
          constructor
          · intro _
            have hs2 : gstep (sipserMachine hq M) ⟨.main (.dfsTestPred c.state kf), c.head + 1, c.tape⟩ =
                some ⟨.main (.dfsChild c.state ⟨kf.val + 1, by omega⟩), c.head, c.tape⟩ := by
              unfold gstep; rw [hread2]
              simp [sipserMachine, hdec, oppDir, hδ,
                    list_set_eq_self c.tape c.head curB hget]
            exact (GReaches.step hs1).trans (GReaches.step hs2)
          · intro p hp; rw [hpred] at hp; cases hp
      · -- c.head = L => c.head + 1 = L + 1 => Test at .rend
        have hget : c.tape[c.head]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
        have hread2 : gread (⟨.main (.dfsTestPred c.state kf), c.head + 1, c.tape⟩ : GConfig (St q)) = .rend := by
          simp [gread, hget]
        by_cases hcond : oldB = 0 ∧ M.δ qp .rend = some (c.state, .rend, .L)
        · have hpred : predOf M c kf = some ⟨qp, c.head + 1, c.tape⟩ := by
            simp [predOf, hdec, hgt, hget, hcond]
          constructor
          · intro hnone; rw [hpred] at hnone; cases hnone
          · intro p hp
            rw [hpred] at hp; cases hp
            have hstay := stay_reaches (hq := hq) (M := M)
              (s := .dfsTestPred c.state kf) (s' := .dfsVisit qp) (hd := c.head + 1) (t := c.tape)
              (by rw [hv.1]; omega) (by omega)
              (by rw [hread2]; simp [sipserMachine, hdec, hcond])
            exact (GReaches.step hs1).trans hstay
        · have hpred : predOf M c kf = none := by
            simp [predOf, hdec, hgt, hget, hcond]
          constructor
          · intro _
            have hs2 : gstep (sipserMachine hq M) ⟨.main (.dfsTestPred c.state kf), c.head + 1, c.tape⟩ =
                some ⟨.main (.dfsChild c.state ⟨kf.val + 1, by omega⟩), c.head, c.tape⟩ := by
              unfold gstep; rw [hread2]
              simp [sipserMachine, hdec, hcond]
            exact (GReaches.step hs1).trans (GReaches.step hs2)
          · intro p hp; rw [hpred] at hp; cases hp

private theorem dfs_correct {q : Nat} {hq : 0 < q} {M : Machine q}
    (n : Nat) (hn : 1 ≤ n) :
    ∀ (m : Nat) (c : Config q) (t : Nat),
      ValidCfg (n + 2) c →
      HaltsAt M c t →
      cfgBound q (n + 2) - t ≤ m →
      ((∃ s, run M s (unaryInput q hq n) = some c) →
        ∃ hd' tp', GReaches (sipserMachine hq M)
          ⟨.main (.dfsVisit c.state), c.head, c.tape⟩ ⟨.main .loopForever, hd', tp'⟩) ∧
      ((∀ s, run M s (unaryInput q hq n) ≠ some c) →
        GReaches (sipserMachine hq M)
          ⟨.main (.dfsVisit c.state), c.head, c.tape⟩
          ⟨.main (.dfsChild c.state ⟨4 * q, by omega⟩), c.head, c.tape⟩) := by
  intro m
  induction m with
  | zero =>
    intro c t hv ht hle
    have hlt := halt_bound_cfg hv ht
    omega
  | succ m ih =>
    intro c t hv ht hle
    have hvis := dfsVisit_reaches (hq := hq) (M := M) n hn c hv
    -- Helper: inner loop over child indices k = 4*q - r .. 4*q
    have hloop : ∀ (r : Nat) (k : Nat) (hkr : k + r = 4 * q),
        ((∃ kf : Fin (4 * q), k ≤ kf.val ∧ ∃ p, predOf M c kf = some p ∧ ∃ s, run M s (unaryInput q hq n) = some p) →
          ∃ hd' tp', GReaches (sipserMachine hq M)
            ⟨.main (.dfsChild c.state ⟨k, by omega⟩), c.head, c.tape⟩ ⟨.main .loopForever, hd', tp'⟩) ∧
        ((∀ kf : Fin (4 * q), k ≤ kf.val → ∀ p, predOf M c kf = some p → ∀ s, run M s (unaryInput q hq n) ≠ some p) →
          GReaches (sipserMachine hq M)
            ⟨.main (.dfsChild c.state ⟨k, by omega⟩), c.head, c.tape⟩
            ⟨.main (.dfsChild c.state ⟨4 * q, by omega⟩), c.head, c.tape⟩) := by
      intro r
      induction r with
      | zero =>
        intro k hkr
        have hk : k = 4 * q := by omega
        subst hk
        constructor
        · intro ⟨kf, hge, _⟩; have := kf.isLt; omega
        · intro _; exact GReaches.refl _
      | succ r ihr =>
        intro k hkr
        let kf : Fin (4 * q) := ⟨k, by omega⟩
        have htry := dfsChild_try (hq := hq) (M := M) (by omega : 1 ≤ n + 2) c hv kf
        have hnext := ihr (k + 1) (by omega)
        cases hp : predOf M c kf with
        | none =>
          have hstep := htry.1 hp
          constructor
          · intro ⟨kf', hge', p', hp', hs'⟩
            have hne : kf'.val ≠ k := by
              intro hEq
              have : kf' = kf := Fin.ext hEq
              rw [this, hp] at hp'; cases hp'
            obtain ⟨hd', tp', hre⟩ := hnext.1 ⟨kf', by omega, p', hp', hs'⟩
            exact ⟨hd', tp', hstep.trans hre⟩
          · intro hall
            have hre := hnext.2 (fun kf' hge' => hall kf' (by omega))
            exact hstep.trans hre
        | some p =>
          have hstep_down := htry.2 p hp
          obtain ⟨hvp, hstp, hback⟩ := predOf_sound hv hp
          have htp : HaltsAt M p (t + 1) := by
            rcases ht with ⟨ce, hrt, hst⟩
            exact ⟨ce, by simp [run, hstp, hrt], hst⟩
          have htp_lt := halt_bound_cfg hvp htp
          have hrec := ih p (t + 1) hvp htp (by omega)
          have hstep_up : GReaches (sipserMachine hq M)
              ⟨.main (.dfsChild p.state ⟨4 * q, by omega⟩), p.head, p.tape⟩
              ⟨.main (.dfsChild c.state ⟨k + 1, by omega⟩), c.head, c.tape⟩ :=
            GReaches.step (hback hq)
          constructor
          · intro ⟨kf', hge', p', hp', hs'⟩
            by_cases hexP : ∃ s, run M s (unaryInput q hq n) = some p
            · obtain ⟨hd', tp', hre⟩ := hrec.1 hexP
              exact ⟨hd', tp', hstep_down.trans hre⟩
            · have hne : kf'.val ≠ k := by
                intro hEq
                have : kf' = kf := Fin.ext hEq
                rw [this, hp] at hp'; cases hp'
                exact hexP hs'
              have hnoP : ∀ s, run M s (unaryInput q hq n) ≠ some p := fun s h => hexP ⟨s, h⟩
              have hdoneP := hrec.2 hnoP
              obtain ⟨hd', tp', hre⟩ := hnext.1 ⟨kf', by omega, p', hp', hs'⟩
              exact ⟨hd', tp', hstep_down.trans (hdoneP.trans (hstep_up.trans hre))⟩
          · intro hall
            have hnoP : ∀ s, run M s (unaryInput q hq n) ≠ some p := hall kf (Nat.le_refl k) p hp
            have hdoneP := hrec.2 hnoP
            have hre := hnext.2 (fun kf' hge' => hall kf' (by omega))
            exact hstep_down.trans (hdoneP.trans (hstep_up.trans hre))
    have hloop0 := hloop (4 * q) 0 (by omega)
    constructor
    · intro ⟨s, hs⟩
      by_cases hEq : c = unaryInput q hq n
      · exact hvis.1 hEq
      · cases s with
        | zero => simp [run] at hs; exact absurd hs.symm hEq
        | succ s' =>
          rw [show s' + 1 = s' + 1 from rfl, run_add] at hs
          cases hrp : run M s' (unaryInput q hq n) with
          | none => simp [hrp] at hs
          | some p =>
            rw [hrp] at hs
            simp only [run, Option.bind_some] at hs
            cases hsp : step M p with
            | none => simp [hsp] at hs
            | some c' =>
              rw [hsp] at hs; simp only [Option.bind_some, Option.some.injEq] at hs
              subst hs
              have hvu : ValidCfg (n + 2) (unaryInput q hq n) := ⟨by simp [unaryInput], by simp [unaryInput]⟩
              have hvp := run_preserves_valid s' hvu hrp
              obtain ⟨kf, hpkf⟩ := predOf_complete hvp hsp
              obtain ⟨hd', tp', hre⟩ := hloop0.1 ⟨kf, Nat.zero_le _, p, hpkf, s', hrp⟩
              exact ⟨hd', tp', (hvis.2 hEq).trans hre⟩
    · intro hno
      have hne : c ≠ unaryInput q hq n := fun hEq => hno 0 (by simp [run, hEq])
      have hall : ∀ kf : Fin (4 * q), 0 ≤ kf.val → ∀ p, predOf M c kf = some p → ∀ s, run M s (unaryInput q hq n) ≠ some p := by
        intro kf _ p hp s hrs
        obtain ⟨_, hstp, _⟩ := predOf_sound hv hp
        apply hno (s + 1)
        rw [run_add, hrs]
        simp [run, hstp]
      exact (hvis.2 hne).trans (hloop0.2 hall)


/-! ## Section 7: Big-endian tape increment, outer enumeration, and `NegationClosed` -/

private def binVal : List (Fin 2) → Nat
  | [] => 0
  | b :: t => b.val * 2 ^ t.length + binVal t

private theorem binVal_lt (t : List (Fin 2)) : binVal t < 2 ^ t.length := by
  induction t with
  | nil => decide
  | cons b t ih =>
    simp only [binVal, List.length_cons, Nat.pow_succ]
    have hb := b.isLt
    rcases (show b.val = 0 ∨ b.val = 1 by omega) with h0 | h1
    · rw [h0]; omega
    · rw [h1]; omega

private theorem binVal_inj : ∀ {u v : List (Fin 2)},
    u.length = v.length → binVal u = binVal v → u = v := by
  intro u
  induction u with
  | nil => intro v hl _; cases v with | nil => rfl | cons _ _ => simp at hl
  | cons a u ih =>
    intro v hl hb
    cases v with
    | nil => simp at hl
    | cons b v =>
      simp only [List.length_cons] at hl
      simp only [binVal] at hb
      have hu := binVal_lt u
      have hv := binVal_lt v
      have hl' : u.length = v.length := by omega
      rw [hl'] at hu hb
      have ha := a.isLt
      have hb' := b.isLt
      have hab : a.val = b.val := by
        by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
        · omega
        · have hb1 : b.val = 1 := by omega
          rw [ha0, hb1] at hb; simp at hb; omega
        · have ha1 : a.val = 1 := by omega
          rw [ha1, hb0] at hb; simp at hb; omega
        · omega
      have hbuv : binVal u = binVal v := by rw [hab] at hb; omega
      rw [Fin.ext hab, ih hl' hbuv]

private theorem binVal_replicate_zero (k : Nat) : binVal (List.replicate k 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, binVal, ih]

private theorem binVal_set_zero_to_one (t : List (Fin 2)) (i : Nat) (hi : i < t.length)
    (h0 : t[i]? = some 0) :
    binVal (t.set i 1) = binVal t + 2 ^ (t.length - 1 - i) := by
  induction t generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
      subst h0
      simp [List.set, binVal]
      omega
    | succ j =>
      simp only [List.length_cons] at hi
      simp only [List.getElem?_cons_succ] at h0
      have hrec := ih j (by omega) h0
      simp only [List.set, binVal, List.length_set, List.length_cons]
      have hsub : t.length + 1 - 1 - (j + 1) = t.length - 1 - j := by omega
      rw [hrec, hsub]
      omega

private theorem binVal_set_one_to_zero (t : List (Fin 2)) (i : Nat) (hi : i < t.length)
    (h1 : t[i]? = some 1) :
    binVal (t.set i 0) + 2 ^ (t.length - 1 - i) = binVal t := by
  induction t generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
      subst h1
      simp [List.set, binVal]
      omega
    | succ j =>
      simp only [List.length_cons] at hi
      simp only [List.getElem?_cons_succ] at h1
      have hrec := ih j (by omega) h1
      simp only [List.set, binVal, List.length_set, List.length_cons]
      have hsub : t.length + 1 - 1 - (j + 1) = t.length - 1 - j := by omega
      rw [hsub]
      omega

private theorem incTape_loop {q : Nat} {hq : 0 < q} {M : Machine q} :
    ∀ (hd : Nat) (t : List (Fin 2)),
      1 ≤ t.length → hd ≤ t.length →
      ((∀ j < hd, t[j]? = some 1) →
        GHalts (sipserMachine hq M) ⟨.main .incTape, hd, t⟩) ∧
      ((∃ j < hd, t[j]? = some 0) →
        ∃ t' : List (Fin 2), t'.length = t.length ∧
          binVal t' = binVal t + 2 ^ (t.length - hd) ∧
          GReaches (sipserMachine hq M) ⟨.main .incTape, hd, t⟩
            ⟨.main (.checkRoot ⟨0, hq⟩), 0, t'⟩) := by
  intro hd
  induction hd with
  | zero =>
    intro t _ _
    constructor
    · intro _
      refine ⟨0, ⟨.main .incTape, 0, t⟩, rfl, ?_⟩
      unfold gstep; simp [gread, sipserMachine]
    · intro ⟨j, hj, _⟩; omega
  | succ k ih =>
    intro t htlen hkle
    have hlt : k < t.length := by omega
    have hget : t[k]? = some (t[k]'hlt) := List.getElem?_eq_getElem hlt
    have hread : gread (⟨.main .incTape, k + 1, t⟩ : GConfig (St q)) = .work (t[k]'hlt) := by
      simp [gread, hget]
    rcases (show (t[k]'hlt) = 0 ∨ (t[k]'hlt) = 1 by
      rcases t[k]'hlt with ⟨v, hv⟩; cases v with | zero => exact Or.inl rfl | succ v' => cases v' with | zero => exact Or.inr rfl | succ _ => omega) with h0 | h1
    · have hk0 : t[k]? = some 0 := by rw [hget, h0]
      constructor
      · intro hall
        have h1' := hall k (by omega)
        rw [hk0] at h1'; cases h1'
      · intro _
        let t' := t.set k 1
        have hs1 : gstep (sipserMachine hq M) ⟨.main .incTape, k + 1, t⟩ =
            some ⟨.main .rewindToLend, k, t'⟩ := by
          unfold gstep; rw [hread, h0]; simp [sipserMachine, t']
        have hrew := rewind_loop (hq := hq) (M := M) .rewindToLend (fun _ => rfl)
          t' k (by simp [t']; omega)
        have hstay := stay_reaches (hq := hq) (M := M)
          (s := .rewindToLend) (s' := .checkRoot ⟨0, hq⟩) (hd := 0) (t := t')
          (by simp [t']; omega) (by omega) (by simp [gread, sipserMachine])
        have hbv := binVal_set_zero_to_one t k hlt hk0
        have hsub : t.length - 1 - k = t.length - (k + 1) := by omega
        rw [hsub] at hbv
        exact ⟨t', by simp [t'], hbv, (GReaches.step hs1).trans (hrew.trans hstay)⟩
    · have hk1 : t[k]? = some 1 := by rw [hget, h1]
      let t1 := t.set k 0
      have hs1 : gstep (sipserMachine hq M) ⟨.main .incTape, k + 1, t⟩ =
          some ⟨.main .incTape, k, t1⟩ := by
        unfold gstep; rw [hread, h1]; simp [sipserMachine, t1]
      have hrec := ih t1 (by simp [t1]; omega) (by simp [t1]; omega)
      have hget_lt : ∀ j < k, t1[j]? = t[j]? := by
        intro j hj; simp only [t1]; rw [List.getElem?_set_ne (by omega)]
      constructor
      · intro hall
        have hall1 : ∀ j < k, t1[j]? = some 1 := fun j hj => by rw [hget_lt j hj]; exact hall j (by omega)
        exact ghalts_of_reaches (GReaches.step hs1) (hrec.1 hall1)
      · intro ⟨j, hj, hj0⟩
        have hjk : j < k := by
          by_cases hEq : j = k
          · subst hEq; rw [hk1] at hj0; cases hj0
          · omega
        have hex1 : ∃ j < k, t1[j]? = some 0 := ⟨j, hjk, by rw [hget_lt j hjk]; exact hj0⟩
        obtain ⟨t', ht'len, hbv', hre'⟩ := hrec.2 hex1
        have hbv1 := binVal_set_one_to_zero t k hlt hk1
        have hsub1 : t.length - 1 - k = t.length - (k + 1) := by omega
        have hpow : 2 ^ (t1.length - k) = 2 * 2 ^ (t.length - (k + 1)) := by
          have hl : t1.length = t.length := by simp [t1]
          rw [hl, show t.length - k = (t.length - (k + 1)) + 1 by omega, Nat.pow_succ]
          omega
        dsimp only [t1] at hbv'
        rw [hpow] at hbv'
        rw [hsub1] at hbv1
        exact ⟨t', by simp [t1] at ht'len; exact ht'len, by omega, (GReaches.step hs1).trans hre'⟩

private theorem binVal_all_ones (t : List (Fin 2)) (hall : ∀ j < t.length, t[j]? = some 1) :
    binVal t + 1 = 2 ^ t.length := by
  induction t with
  | nil => decide
  | cons a t ih =>
    have h0 := hall 0 (by simp)
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
    subst h0
    have hall' : ∀ j < t.length, t[j]? = some 1 := fun j hj => by
      have := hall (j + 1) (by simp; omega)
      simpa using this
    have hrec := ih hall'
    simp only [binVal, List.length_cons, Nat.pow_succ]
    omega

private def cfgRank {q : Nat} (L : Nat) (c : Config q) : Nat :=
  binVal c.tape * ((L + 2) * q) + c.head * q + c.state.val

private theorem cfgRank_lt {q L : Nat} (c : Config q) (hv : ValidCfg L c) :
    cfgRank L c < 2 ^ L * ((L + 2) * q) := by
  unfold cfgRank
  have hst := c.state.isLt
  have hhd : c.head < L + 2 := by have := hv.2; omega
  have hbv : binVal c.tape < 2 ^ L := by rw [← hv.1]; exact binVal_lt c.tape
  have h1 : c.head * q + c.state.val < (L + 2) * q := by
    have hle : c.head + 1 ≤ L + 2 := hhd
    have hm : (c.head + 1) * q ≤ (L + 2) * q := Nat.mul_le_mul_right q hle
    rw [Nat.add_mul, Nat.one_mul] at hm
    omega
  have hle2 : binVal c.tape + 1 ≤ 2 ^ L := hbv
  have hm2 : (binVal c.tape + 1) * ((L + 2) * q) ≤ 2 ^ L * ((L + 2) * q) :=
    Nat.mul_le_mul_right _ hle2
  rw [Nat.add_mul, Nat.one_mul] at hm2
  omega

private theorem cfgRank_inj {q L : Nat} (hq : 0 < q) {c1 c2 : Config q}
    (hv1 : ValidCfg L c1) (hv2 : ValidCfg L c2)
    (hEq : cfgRank L c1 = cfgRank L c2) : c1 = c2 := by
  unfold cfgRank at hEq
  have hs1 := c1.state.isLt
  have hs2 := c2.state.isLt
  have hh1 : c1.head < L + 2 := by have := hv1.2; omega
  have hh2 : c2.head < L + 2 := by have := hv2.2; omega
  have hrew : ∀ (b h s : Nat), b * ((L + 2) * q) + h * q + s = s + (b * (L + 2) + h) * q := by
    intro b h s
    rw [Nat.add_mul (b * (L + 2)) h q, Nat.mul_assoc]
    omega
  have hst_val : c1.state.val = c2.state.val := by
    have m1 : (binVal c1.tape * ((L + 2) * q) + c1.head * q + c1.state.val) % q = c1.state.val := by
      rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs1]
    have m2 : (binVal c2.tape * ((L + 2) * q) + c2.head * q + c2.state.val) % q = c2.state.val := by
      rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs2]
    rw [← m1, hEq, m2]
  have hq_div : binVal c1.tape * (L + 2) + c1.head = binVal c2.tape * (L + 2) + c2.head := by
    have hmul : (binVal c1.tape * (L + 2) + c1.head) * q = (binVal c2.tape * (L + 2) + c2.head) * q := by
      have e1 := hrew (binVal c1.tape) c1.head c1.state.val
      have e2 := hrew (binVal c2.tape) c2.head c2.state.val
      omega
    exact Nat.eq_of_mul_eq_mul_right hq hmul
  have hhd_eq : c1.head = c2.head := by
    have m1 : (binVal c1.tape * (L + 2) + c1.head) % (L + 2) = c1.head := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hh1]
    have m2 : (binVal c2.tape * (L + 2) + c2.head) % (L + 2) = c2.head := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hh2]
    rw [← m1, hq_div, m2]
  have hbv_eq : binVal c1.tape = binVal c2.tape := by
    have : binVal c1.tape * (L + 2) = binVal c2.tape * (L + 2) := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  have htp_eq : c1.tape = c2.tape := binVal_inj (by rw [hv1.1, hv2.1]) hbv_eq
  cases c1; cases c2; simp only [Config.mk.injEq] at *
  exact ⟨Fin.ext hst_val, hhd_eq, htp_eq⟩

private theorem enum_step_or_halt {q : Nat} {hq : 0 < q} {M : Machine q}
    (n : Nat) (hn : 1 ≤ n) (c : Config q) (hv : ValidCfg (n + 2) c)
    (hno : ¬ (step M c = none ∧ ∃ s, run M s (unaryInput q hq n) = some c)) :
    (cfgRank (n + 2) c + 1 = 2 ^ (n + 2) * ((n + 2 + 2) * q) ∧
      GHalts (sipserMachine hq M) ⟨.main (.checkRoot c.state), c.head, c.tape⟩) ∨
    (∃ c' : Config q, ValidCfg (n + 2) c' ∧
      cfgRank (n + 2) c' = cfgRank (n + 2) c + 1 ∧
      GReaches (sipserMachine hq M)
        ⟨.main (.checkRoot c.state), c.head, c.tape⟩
        ⟨.main (.checkRoot c'.state), c'.head, c'.tape⟩) := by
  have htoNext : GReaches (sipserMachine hq M)
      ⟨.main (.checkRoot c.state), c.head, c.tape⟩
      ⟨.main (.nextCfg c.state), c.head, c.tape⟩ := by
    by_cases hhalt : isHaltingCell M c.state (read c) = true
    · have hstepNone : step M c = none := (isHaltingCell_iff M c hv).mp hhalt
      have hnotReach : ∀ s, run M s (unaryInput q hq n) ≠ some c := fun s hs => hno ⟨hstepNone, s, hs⟩
      have hstay1 := stay_reaches (hq := hq) (M := M)
        (s := .checkRoot c.state) (s' := .dfsVisit c.state) (hd := c.head) (t := c.tape)
        (by rw [hv.1]; omega) (by rw [hv.1]; exact hv.2)
        (by simp [sipserMachine, gread_eq_read _ c.state, hhalt])
      have ht0 : HaltsAt M c 0 := ⟨c, rfl, hstepNone⟩
      have hdfs := (dfs_correct (hq := hq) (M := M) n hn (cfgBound q (n + 2)) c 0 hv ht0 (by omega)).2 hnotReach
      have hstay2 := stay_reaches (hq := hq) (M := M)
        (s := .dfsChild c.state ⟨4 * q, by omega⟩) (s' := .nextCfg c.state) (hd := c.head) (t := c.tape)
        (by rw [hv.1]; omega) (by rw [hv.1]; exact hv.2)
        (by simp [sipserMachine, gread_eq_read _ c.state, hhalt])
      exact hstay1.trans (hdfs.trans hstay2)
    · exact stay_reaches (hq := hq) (M := M)
        (s := .checkRoot c.state) (s' := .nextCfg c.state) (hd := c.head) (t := c.tape)
        (by rw [hv.1]; omega) (by rw [hv.1]; exact hv.2)
        (by simp [sipserMachine, gread_eq_read _ c.state, hhalt])
  by_cases hst : c.state.val + 1 < q
  · right
    let c' : Config q := ⟨⟨c.state.val + 1, hst⟩, c.head, c.tape⟩
    have hstay := stay_reaches (hq := hq) (M := M)
      (s := .nextCfg c.state) (s' := .checkRoot ⟨c.state.val + 1, hst⟩) (hd := c.head) (t := c.tape)
      (by rw [hv.1]; omega) (by rw [hv.1]; exact hv.2)
      (by simp [sipserMachine, hst])
    exact ⟨c', ⟨hv.1, hv.2⟩, by unfold cfgRank; dsimp [c']; omega, htoNext.trans hstay⟩
  · have hstMax : c.state.val + 1 = q := by have := c.state.isLt; omega
    by_cases hhd : c.head < n + 3
    · right
      let c' : Config q := ⟨⟨0, hq⟩, c.head + 1, c.tape⟩
      have hnotR : gread (⟨.main (.nextCfg c.state), c.head, c.tape⟩ : GConfig (St q)) ≠ .rend := by
        intro hr; have := (read_eq_rend_iff c hv).mp hr; omega
      have hle : c.head ≤ c.tape.length := by rw [hv.1]; omega
      have hs : gstep (sipserMachine hq M) ⟨.main (.nextCfg c.state), c.head, c.tape⟩ =
          some ⟨.main (.checkRoot ⟨0, hq⟩), c.head + 1, c.tape⟩ := by
        unfold gstep
        cases hr : gread (⟨.main (.nextCfg c.state), c.head, c.tape⟩ : GConfig (St q)) with
        | rend => exact absurd hr hnotR
        | lend => simp [sipserMachine, hst, hle]
        | work a =>
          have hw := (read_eq_work_iff c hv a).mp hr
          simp [sipserMachine, hst, hle, list_set_eq_self c.tape (c.head - 1) a hw.2.2]
      refine ⟨c', ⟨hv.1, by dsimp [c']; omega⟩, ?_, htoNext.trans (GReaches.step hs)⟩
      unfold cfgRank; dsimp [c']
      have hm : (c.head + 1) * q = c.head * q + q := by rw [Nat.add_mul, Nat.one_mul]
      omega
    · have hhdMax : c.head = n + 3 := by have := hv.2; omega
      have hrend : gread (⟨.main (.nextCfg c.state), c.head, c.tape⟩ : GConfig (St q)) = .rend :=
        (read_eq_rend_iff c hv).mpr hhdMax
      have hs : gstep (sipserMachine hq M) ⟨.main (.nextCfg c.state), c.head, c.tape⟩ =
          some ⟨.main .incTape, n + 2, c.tape⟩ := by
        unfold gstep; rw [hrend]; simp [sipserMachine, hst, hhdMax]
      have hinc := incTape_loop (hq := hq) (M := M) (n + 2) c.tape
        (by rw [hv.1]; omega) (by rw [hv.1]; exact Nat.le_refl _)
      have hmul2 : (n + 3) * q + q = (n + 2 + 2) * q := by
        have h1 : (n + 3 + 1) * q = (n + 3) * q + q := by rw [Nat.add_mul, Nat.one_mul]
        have h2 : n + 3 + 1 = n + 2 + 2 := by omega
        rw [← h2, h1]
      by_cases hall1 : ∀ j < n + 2, c.tape[j]? = some 1
      · left
        have hbvMax : binVal c.tape + 1 = 2 ^ (n + 2) := by
          have := binVal_all_ones c.tape (by rw [hv.1]; exact hall1)
          rw [hv.1] at this; exact this
        refine ⟨?_, ghalts_of_reaches (htoNext.trans (GReaches.step hs)) (hinc.1 hall1)⟩
        unfold cfgRank
        rw [hhdMax]
        have hmul : (binVal c.tape + 1) * ((n + 2 + 2) * q) = 2 ^ (n + 2) * ((n + 2 + 2) * q) := by
          rw [hbvMax]
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      · right
        have hex0 : ∃ j < n + 2, c.tape[j]? = some 0 := by
          by_cases h : ∃ j < n + 2, c.tape[j]? = some 0
          · exact h
          · exfalso; apply hall1; intro j hj
            have hlt : j < c.tape.length := by rw [hv.1]; exact hj
            have hg : c.tape[j]? = some (c.tape[j]'hlt) := List.getElem?_eq_getElem hlt
            rcases (show (c.tape[j]'hlt) = 0 ∨ (c.tape[j]'hlt) = 1 by
              rcases c.tape[j]'hlt with ⟨v, hv'⟩; cases v with | zero => exact Or.inl rfl | succ v' => cases v' with | zero => exact Or.inr rfl | succ _ => omega) with h0 | h1
            · exact absurd ⟨j, hj, by rw [hg, h0]⟩ h
            · rw [hg, h1]
        obtain ⟨t', ht'len, hbv', hre'⟩ := hinc.2 hex0
        rw [hv.1, Nat.sub_self, Nat.pow_zero] at hbv'
        let c' : Config q := ⟨⟨0, hq⟩, 0, t'⟩
        refine ⟨c', ⟨by rw [ht'len, hv.1], by dsimp [c']; omega⟩, ?_, htoNext.trans ((GReaches.step hs).trans hre')⟩
        unfold cfgRank; dsimp [c']
        rw [hbv', hhdMax, Nat.add_mul, Nat.one_mul]
        omega

private theorem enum_correct {q : Nat} {hq : 0 < q} {M : Machine q}
    (n : Nat) (hn : 1 ≤ n) :
    ∀ (rem : Nat) (c : Config q),
      ValidCfg (n + 2) c →
      cfgRank (n + 2) c + rem = 2 ^ (n + 2) * ((n + 2 + 2) * q) →
      ((∃ ch : Config q, ValidCfg (n + 2) ch ∧ cfgRank (n + 2) c ≤ cfgRank (n + 2) ch ∧
          step M ch = none ∧ ∃ s, run M s (unaryInput q hq n) = some ch) →
        ¬ GHalts (sipserMachine hq M) ⟨.main (.checkRoot c.state), c.head, c.tape⟩) ∧
      ((¬ Halts M (unaryInput q hq n)) →
        GHalts (sipserMachine hq M) ⟨.main (.checkRoot c.state), c.head, c.tape⟩) := by
  intro rem
  induction rem with
  | zero =>
    intro c hv hsum
    have hlt := cfgRank_lt c hv
    omega
  | succ rem ih =>
    intro c hv hsum
    by_cases hhit : step M c = none ∧ ∃ s, run M s (unaryInput q hq n) = some c
    · have hhalt : isHaltingCell M c.state (read c) = true := (isHaltingCell_iff M c hv).mpr hhit.1
      have hstay := stay_reaches (hq := hq) (M := M)
        (s := .checkRoot c.state) (s' := .dfsVisit c.state) (hd := c.head) (t := c.tape)
        (by rw [hv.1]; omega) (by rw [hv.1]; exact hv.2)
        (by simp [sipserMachine, gread_eq_read _ c.state, hhalt])
      have ht0 : HaltsAt M c 0 := ⟨c, rfl, hhit.1⟩
      obtain ⟨hd', tp', hloop⟩ :=
        (dfs_correct (hq := hq) (M := M) n hn (cfgBound q (n + 2)) c 0 hv ht0 (by omega)).1 hhit.2
      have hnotH : ¬ GHalts (sipserMachine hq M) ⟨.main (.checkRoot c.state), c.head, c.tape⟩ :=
        not_ghalts_of_reaches (hstay.trans hloop) (loopForever_never_halts hd' tp')
      constructor
      · intro _; exact hnotH
      · intro hnoH
        rcases hhit.2 with ⟨s, hs⟩
        exact absurd ⟨s, c, hs, hhit.1⟩ hnoH
    · rcases enum_step_or_halt (hq := hq) (M := M) n hn c hv hhit with
        ⟨hlast, hhalts⟩ | ⟨c', hvc', hrank', hre'⟩
      · constructor
        · intro ⟨ch, hvch, hle, hst, hs⟩
          have hlt := cfgRank_lt ch hvch
          have hEq : cfgRank (n + 2) ch = cfgRank (n + 2) c := by omega
          have hch_eq : ch = c := cfgRank_inj hq hvch hv hEq
          subst hch_eq
          exact absurd ⟨hst, hs⟩ hhit
        · intro _; exact hhalts
      · have hrec := ih c' hvc' (by omega)
        constructor
        · intro ⟨ch, hvch, hle, hst, hs⟩
          have hne : cfgRank (n + 2) ch ≠ cfgRank (n + 2) c := by
            intro hEq
            have hch_eq : ch = c := cfgRank_inj hq hvch hv hEq
            subst hch_eq
            exact hhit ⟨hst, hs⟩
          exact not_ghalts_of_reaches hre' (hrec.1 ⟨ch, hvch, by omega, hst, hs⟩)
        · intro hnoH
          exact ghalts_of_reaches hre' (hrec.2 hnoH)

theorem NegationClosed : DLBAParity.Targets.NegationClosed := by
  intro f ⟨q, hq, M, hM⟩
  let B := stBij q hq
  have hQ : 0 < stCard q := by unfold stCard coreCard; omega
  refine ⟨stCard q, hQ, toMachine (sipserMachine hq M) B, ?_⟩
  intro n hn
  have hiff := hM n hn
  have hmap : unaryInput (stCard q) hQ n =
      mapCfg B ⟨.main .initClear, 1, List.replicate n 1 ++ [0, 0]⟩ := by
    simp only [unaryInput, mapCfg, B, stBij_init_zero]
  rw [hmap, halts_toMachine_iff]
  have hinit := init_reaches (hq := hq) (M := M) n hn
  let c0 : Config q := ⟨⟨0, hq⟩, 0, List.replicate (n + 2) 0⟩
  have hvc0 : ValidCfg (n + 2) c0 := ⟨by simp [c0], by dsimp [c0]; omega⟩
  have hrank0 : cfgRank (n + 2) c0 = 0 := by
    simp [cfgRank, c0, binVal_replicate_zero]
  have henum := enum_correct (hq := hq) (M := M) n hn
    (2 ^ (n + 2) * ((n + 2 + 2) * q)) c0 hvc0 (by rw [hrank0, Nat.zero_add])
  constructor
  · intro hghalts hfn
    have hMhalts : Halts M (unaryInput q hq n) := hiff.mpr hfn
    rcases hMhalts with ⟨t, ch, hrt, hst⟩
    have hvu : ValidCfg (n + 2) (unaryInput q hq n) := ⟨by simp [unaryInput], by simp [unaryInput]⟩
    have hvch := run_preserves_valid t hvu hrt
    have hnotH := henum.1 ⟨ch, hvch, by omega, hst, t, hrt⟩
    exact not_ghalts_of_reaches hinit hnotH hghalts
  · intro hnotfn
    have hnotM : ¬ Halts M (unaryInput q hq n) := fun h => hnotfn (hiff.mp h)
    exact ghalts_of_reaches hinit (henum.2 hnotM)

end DLBAParity.Solved
