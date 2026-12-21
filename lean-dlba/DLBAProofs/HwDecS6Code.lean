import DLBAProofs.HwDecS6Odo

/-!
# S6U one code, all outcomes: the simulated machine either halts within `b + p0` or survives
`b + p0 + 2^K` steps (→ next code / answer 1), or halts in between (→ answer 0).
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4

theorem classify {q : Nat} (M : Machine q) (c0 : Config q) : ∀ U : Nat,
    (∃ t ct, t ≤ U ∧ run M t c0 = some ct ∧ step M ct = none) ∨
    (∃ cU c', run M U c0 = some cU ∧ step M cU = some c')
  | 0 => by
    cases hs : step M c0 with
    | none => exact Or.inl ⟨0, c0, Nat.le_refl _, rfl, hs⟩
    | some c' => exact Or.inr ⟨c0, c', rfl, hs⟩
  | U + 1 => by
    rcases classify M c0 U with ⟨t, ct, ht, hr, hs⟩ | ⟨cU, c', hr, hs⟩
    · exact Or.inl ⟨t, ct, by omega, hr, hs⟩
    · have hr' : run M (U + 1) c0 = some c' := by rw [run_succ', hr]; simpa using hs
      cases hs' : step M c' with
      | none => exact Or.inl ⟨U + 1, c', Nat.le_refl _, hr', hs'⟩
      | some c'' => exact Or.inr ⟨c', c'', hr', hs'⟩

/-- **One code.** `Good`: every halting time of the simulated machine is `≤ b + p0`. -/
theorem code_good {n : Nat} (hn : 0 < n) (es : List (Ent n)) (hlen : es.length = 4 * n) (hne : 0 < es.length)
    (X : List (Fin 2)) (b p0 k : Nat) (hp0 : 1 ≤ p0) (hp0' : p0 < 2 ^ (k + 1))
    (hgood : ∀ t ct, run (decode (code es hlen)) t (bbStart n hn) = some ct →
      step (decode (code es hlen)) ct = none → t ≤ b + p0 + 2 ^ (k + 1) → t ≤ b + p0) :
    ∃ u ℓ, (ℓ = sL ∨ ℓ = sLm) ∧
      Reach CM (cfg GOL es X b p0 (k + 1) (bbStart n hn) 0) (passCfg es hne X b p0 (k + 1) u ℓ) := by
  have ht0 : (bbStart n hn).tape.length = n := by simp [bbStart]
  have hh0 : (bbStart n hn).head ≤ (bbStart n hn).tape.length + 1 := by simp [bbStart]
  rcases classify (decode (code es hlen)) (bbStart n hn) (b + p0 + 2 ^ (k + 1)) with
    ⟨t, ct, htU, hr, hs⟩ | ⟨cU, c', hr, hs⟩
  · have htb := hgood t ct hr hs htU
    exact ⟨t, mL b t, by unfold mL; split <;> simp,
      pass_halt es hlen hne X b p0 (k + 1) hp0 hp0' (by omega) _ ht0 hh0 t ct htb hr hs⟩
  · exact ⟨_, sLm, Or.inr rfl, pass_run es hlen hne X b p0 k hp0 hp0' _ ht0 hh0 cU c' hr hs⟩

theorem code_bad {n : Nat} (hn : 0 < n) (es : List (Ent n)) (hlen : es.length = 4 * n)
    (X : List (Fin 2)) (b p0 K : Nat) (hp0 : 1 ≤ p0) (hp0' : p0 < 2 ^ K)
    (t : Nat) (ct : Config n) (htb : b + p0 < t) (htU : t ≤ b + p0 + 2 ^ K)
    (hr : run (decode (code es hlen)) t (bbStart n hn) = some ct) (hs : step (decode (code es hlen)) ct = none) :
    ∃ T', Reach CM (cfg GOL es X b p0 K (bbStart n hn) 0) ⟨ix (.raw rZ), 0, 0 :: T'⟩ ∧
      step CM ⟨ix (.raw rZ), 0, 0 :: T'⟩ = none :=
  fail_halt es hlen X b p0 K hp0 hp0' _ (by simp [bbStart]) (by simp [bbStart]) t ct htb htU hr hs

/-! ## All codes -/

/-- `Good b p0 K es`: the machine coded by `es` (if well-formed) never halts at a time in `(b+p0, b+p0+2^K]`. -/
def Good {n : Nat} (hn : 0 < n) (b p0 K : Nat) (es : List (Ent n)) : Prop :=
  ∀ (hlen : es.length = 4 * n) t ct, run (decode (code es hlen)) t (bbStart n hn) = some ct →
    step (decode (code es hlen)) ct = none → t ≤ b + p0 + 2 ^ K → t ≤ b + p0

/-- `ends es f`: incrementing from `es` overflows within `f` increments. -/
def ends {n : Nat} : List (Ent n) → Nat → Prop
  | _, 0 => False
  | es, f + 1 => match incL es with
    | none => True
    | some es' => ends es' f

/-- The tables visited from `es` (fuel `f`). -/
def orb {n : Nat} : List (Ent n) → Nat → List (List (Ent n))
  | _, 0 => []
  | es, f + 1 => es :: match incL es with
    | none => []
    | some es' => orb es' f

theorem incL_some_len {n : Nat} (es es' : List (Ent n)) (h : incL es = some es') : 0 < es.length := by
  cases es with
  | nil => simp [incL] at h
  | cons _ _ => simp

/-- **All codes.** From the loop head of `es`, the raw machine halts with first cell `1` iff every
visited code is `Good`. -/
theorem codes {n : Nat} (hn : 0 < n) (N : Nat) (hN : 1 ≤ N) (b p0 k : Nat) (hp0 : 1 ≤ p0)
    (hp0' : p0 < 2 ^ (k + 1)) : ∀ (f : Nat) (es : List (Ent n)), es.length = 4 * n → ends es f →
    ∃ a T', Reach CM (cfg GOL es (List.replicate N 1) b p0 (k + 1) (bbStart n hn) 0) ⟨ix (.raw rZ), 0, a :: T'⟩ ∧
      step CM ⟨ix (.raw rZ), 0, a :: T'⟩ = none ∧ (a = 1 ↔ ∀ es' ∈ orb es f, Good hn b p0 (k + 1) es')
  | 0, es, _, he => by simp [ends] at he
  | f + 1, es, hlen, he => by
    have hne : 0 < es.length := by rw [hlen]; omega
    by_cases hg : Good hn b p0 (k + 1) es
    · obtain ⟨u, ℓ, hℓ, r1⟩ := code_good hn es hlen hne (List.replicate N 1) b p0 k hp0 hp0' (hg hlen)
      cases hi : incL es with
      | none =>
        obtain ⟨T', r2, hs⟩ := (odo_top es hne (List.replicate N 1) b p0 (k + 1) u ℓ hℓ).2 hi
        refine ⟨1, T', r1.trans r2, hs, ?_⟩
        simp only [orb, hi, true_iff, List.mem_cons, List.not_mem_nil, or_false]
        intro es' h; subst h; exact hg
      | some es' =>
        have he' : ends es' f := by simp only [ends, hi] at he; exact he
        have hl' := incL_len _ _ hi
        obtain ⟨a, T', r3, hs, hiff⟩ := codes hn N hN b p0 k hp0 hp0' f es' (by rw [hl', hlen]) he'
        have r2 := pass_next hn es es' hne hi N hN b p0 (k + 1) u ℓ hℓ
        refine ⟨a, T', r1.trans (r2.trans r3), hs, ?_⟩
        rw [hiff]
        simp only [orb, hi, List.mem_cons]
        constructor
        · intro H x hx; rcases hx with rfl | hx
          · exact hg
          · exact H x hx
        · intro H x hx; exact H x (Or.inr hx)
    · have hg' : ∃ t ct, run (decode (code es hlen)) t (bbStart n hn) = some ct ∧
          step (decode (code es hlen)) ct = none ∧ t ≤ b + p0 + 2 ^ (k + 1) ∧ ¬ t ≤ b + p0 :=
        Classical.byContradiction fun H => hg fun _ t ct hr hs hU =>
          Classical.byContradiction fun hb => H ⟨t, ct, hr, hs, hU, hb⟩
      obtain ⟨t, ct, hr, hs, htU, htb⟩ := hg'
      obtain ⟨T', r, hz⟩ := code_bad hn es hlen (List.replicate N 1) b p0 (k + 1) hp0 hp0' t ct (by omega) htU hr hs
      refine ⟨0, T', r, hz, ?_⟩
      constructor
      · intro h; cases h
      · intro H; exact absurd (H es (by simp [orb])) hg

end DLBAParity.HwDec6.Loop

/-!
# S6U enumeration: every machine is `decode` of some table; the odometer from the zero table
visits every table of length `4n` and overflows.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4

/-! ## decode is onto -/

def clsCell : Fin 4 → Cell
  | ⟨0, _⟩ => .lend
  | ⟨1, _⟩ => .work 0
  | ⟨2, _⟩ => .work 1
  | ⟨_ + 3, _⟩ => .rend

theorem clsCell_clsOf : ∀ x : Cell, clsCell (clsOf x) = x
  | .lend => rfl
  | .work a => by rcases fin2 a with rfl | rfl <;> rfl
  | .rend => rfl

def cbits : Cell → Fin 2 × Fin 2
  | .lend => (0, 0)
  | .work a => if a = 0 then (0, 1) else (1, 0)
  | .rend => (1, 1)

theorem cellOf_cbits : ∀ x : Cell, cellOf (cbits x).1 (cbits x).2 = x
  | .lend => rfl
  | .work a => by rcases fin2 a with rfl | rfl <;> rfl
  | .rend => rfl

def encE {n : Nat} (s : Fin n) : Option (Fin n × Cell × Dir) → Ent n
  | none => ⟨0, 0, 0, 0, s⟩
  | some (q, w, d) => ⟨1, (cbits w).1, (cbits w).2, if d = .L then 0 else 1, q⟩

theorem decE_encE {n : Nat} (s : Fin n) : ∀ o, decE (encE s o) = o
  | none => rfl
  | some (q, w, d) => by
    simp only [decE, encE]
    rw [cellOf_cbits]
    cases d <;> rfl

theorem decode_onto {n : Nat} (M : Machine n) :
    decode (fun s r => encE s (M.δ s (clsCell r))) = M := by
  cases M with
  | mk δ =>
    simp only [decode, Machine.mk.injEq]
    funext s c
    rw [decE_encE, clsCell_clsOf]

/-- The table of a code function. -/
def tblOf {n : Nat} (C : Fin n → Fin 4 → Ent n) : List (Ent n) :=
  List.ofFn (fun i : Fin (4 * n) => C ⟨i.val / 4, by omega⟩ ⟨i.val % 4, by omega⟩)

theorem tblOf_len {n : Nat} (C : Fin n → Fin 4 → Ent n) : (tblOf C).length = 4 * n := by simp [tblOf]

theorem code_tblOf {n : Nat} (C : Fin n → Fin 4 → Ent n) : code (tblOf C) (tblOf_len C) = C := by
  funext s r
  simp only [code, tblOf, List.getElem_ofFn]
  congr 1
  · apply Fin.ext; simp <;> omega
  · apply Fin.ext; simp <;> omega

theorem machine_code {n : Nat} (M : Machine n) :
    ∃ es : List (Ent n), ∃ h : es.length = 4 * n, decode (code es h) = M :=
  ⟨tblOf _, tblOf_len _, by rw [code_tblOf]; exact decode_onto M⟩

/-! ## The odometer counts -/

def bv (d s1 s2 dir : Fin 2) : Nat := 8 * d.val + 4 * s1.val + 2 * s2.val + dir.val

theorem bv_lt : ∀ d s1 s2 dir : Fin 2, bv d s1 s2 dir < 16 := by decide

theorem bv_inc : ∀ d s1 s2 dir : Fin 2, ¬ (d = 1 ∧ s1 = 1 ∧ s2 = 1 ∧ dir = 1) →
    bv (inc4v d s1 s2 dir).1 (inc4v d s1 s2 dir).2.1 (inc4v d s1 s2 dir).2.2.1 (inc4v d s1 s2 dir).2.2.2 =
      bv d s1 s2 dir + 1 := by decide

theorem bv_max : ∀ d s1 s2 dir : Fin 2, (d = 1 ∧ s1 = 1 ∧ s2 = 1 ∧ dir = 1) ↔ bv d s1 s2 dir = 15 := by decide

theorem bv_inj : ∀ d s1 s2 dir d' s1' s2' dir' : Fin 2, bv d s1 s2 dir = bv d' s1' s2' dir' →
    d = d' ∧ s1 = s1' ∧ s2 = s2' ∧ dir = dir' := by decide

def ev {n : Nat} (e : Ent n) : Nat := bv e.d e.s1 e.s2 e.dir * n + e.q.val

theorem ev_lt {n : Nat} (e : Ent n) : ev e < 16 * n := by
  have h1 := bv_lt e.d e.s1 e.s2 e.dir
  have h2 := e.q.isLt
  unfold ev
  have : bv e.d e.s1 e.s2 e.dir * n + n ≤ 16 * n := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n (show (bv e.d e.s1 e.s2 e.dir).succ ≤ 16 by omega)
  omega

theorem ev_inj {n : Nat} (e e' : Ent n) (h : ev e = ev e') : e = e' := by
  rcases e with ⟨d, s1, s2, dir, q⟩
  rcases e' with ⟨d', s1', s2', dir', q'⟩
  simp only [ev] at h
  have hq := q.isLt
  have hq' := q'.isLt
  have h1 : bv d s1 s2 dir = bv d' s1' s2' dir' := by
    have a := Nat.add_mul_div_right q.val (bv d s1 s2 dir) (show 0 < n by omega)
    have b := Nat.add_mul_div_right q'.val (bv d' s1' s2' dir') (show 0 < n by omega)
    rw [Nat.div_eq_of_lt hq, Nat.add_comm q.val, h] at a
    rw [Nat.div_eq_of_lt hq', Nat.add_comm q'.val] at b
    omega
  obtain ⟨rfl, rfl, rfl, rfl⟩ := bv_inj _ _ _ _ _ _ _ _ h1
  have : q = q' := Fin.ext (by omega)
  subst this; rfl

theorem incE_some {n : Nat} (e e' : Ent n) (h : incE e = some e') : ev e' = ev e + 1 := by
  unfold incE at h
  split at h
  · cases h; simp [ev]; omega
  · rename_i hq
    split at h
    · cases h
    · rename_i ha
      cases h
      have hq' : e.q.val + 1 = n := by have := e.q.isLt; omega
      have := bv_inc e.d e.s1 e.s2 e.dir ha
      simp only [ev, this]
      rw [Nat.succ_mul]; omega

theorem incE_none {n : Nat} (e : Ent n) (h : incE e = none) : ev e + 1 = 16 * n := by
  unfold incE at h
  split at h
  · cases h
  · rename_i hq
    split at h
    · rename_i ha
      have hq' : e.q.val + 1 = n := by have := e.q.isLt; omega
      have h15 := (bv_max e.d e.s1 e.s2 e.dir).1 ha
      simp only [ev, h15]; omega
    · cases h

theorem ev_zE {n : Nat} (e : Ent n) : ev (zE e) = 0 := by simp [ev, zE, bv]

def val {n : Nat} : List (Ent n) → Nat
  | [] => 0
  | e :: es => ev e + 16 * n * val es

theorem val_lt {n : Nat} : ∀ es : List (Ent n), val es < (16 * n) ^ es.length
  | [] => by simp [val]
  | e :: es => by
    have h1 := ev_lt e
    have h2 := val_lt es
    simp only [val, List.length_cons, Nat.pow_succ]
    have : 16 * n * val es + 16 * n ≤ (16 * n) ^ es.length * (16 * n) := by
      rw [Nat.mul_comm ((16 * n) ^ es.length), ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2
    omega

theorem val_inj {n : Nat} : ∀ es es' : List (Ent n), es.length = es'.length → val es = val es' → es = es'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | e :: es, e' :: es', hl, hv => by
    simp only [val] at hv
    have a := ev_lt e
    have b := ev_lt e'
    have hpos : 0 < 16 * n := by omega
    have h1 : val es = val es' := by
      have x := Nat.add_mul_div_left (ev e) (val es) hpos
      have y := Nat.add_mul_div_left (ev e') (val es') hpos
      rw [Nat.div_eq_of_lt a, hv] at x
      rw [Nat.div_eq_of_lt b] at y
      omega
    rw [h1] at hv
    have h2 : ev e = ev e' := by omega
    rw [ev_inj e e' h2, val_inj es es' (by simpa using hl) h1]

theorem incL_some {n : Nat} : ∀ es es' : List (Ent n), incL es = some es' → val es' = val es + 1
  | [], _, h => by simp [incL] at h
  | e :: es, es', h => by
    rw [incL_cons] at h
    split at h
    · rename_i e' he; cases h; simp only [val, incE_some e e' he]; omega
    · rename_i he
      cases hi : incL es with
      | none => rw [hi] at h; cases h
      | some es2 =>
        rw [hi] at h; cases h
        have he' : incE e = none := by cases h' : incE e <;> simp_all
        have a := incE_none e he'
        have b := incL_some es es2 hi
        simp only [val, ev_zE, b, Nat.mul_succ]; omega

theorem incL_none {n : Nat} : ∀ es : List (Ent n), incL es = none → val es + 1 = (16 * n) ^ es.length
  | [], _ => by simp [val]
  | e :: es, h => by
    rw [incL_cons] at h
    split at h
    · cases h
    · rename_i he
      have he' : incE e = none := by cases h' : incE e <;> simp_all
      have hi : incL es = none := by cases h' : incL es <;> simp_all
      have a := incE_none e he'
      have b := incL_none es hi
      simp only [val, List.length_cons, Nat.pow_succ]
      rw [← b, Nat.mul_comm (val es + 1), Nat.mul_succ]; omega

/-- Every table of the same length with a value at least `val es` is visited. -/
theorem orb_cover {n : Nat} (es0 : List (Ent n)) : ∀ (d : Nat) (es : List (Ent n)) (f : Nat), d < f →
    es.length = es0.length → val es + d = val es0 → es0 ∈ orb es f
  | 0, es, f + 1, _, hl, hv => by
    rw [val_inj es es0 hl (by omega)]; simp [orb]
  | d + 1, es, f + 1, hdf, hl, hv => by
    simp only [orb, List.mem_cons]
    right
    cases hi : incL es with
    | none =>
      have a := incL_none es hi
      have b := val_lt es0
      rw [← hl] at b; omega
    | some es' =>
      exact orb_cover es0 d es' f (by omega) (by rw [incL_len _ _ hi, hl]) (by rw [incL_some _ _ hi]; omega)

theorem ends_of {n : Nat} : ∀ (f : Nat) (es : List (Ent n)), (16 * n) ^ es.length ≤ val es + f → ends es f
  | 0, es, h => by have := val_lt es; omega
  | f + 1, es, h => by
    simp only [ends]
    split
    · trivial
    · rename_i es' hi
      exact ends_of f es' (by rw [incL_len _ _ hi, incL_some _ _ hi]; omega)

def zT (n : Nat) (hn : 0 < n) : List (Ent n) := List.replicate (4 * n) ⟨0, 0, 0, 0, ⟨0, hn⟩⟩

theorem val_rep0 {n : Nat} (hn : 0 < n) : ∀ k, val (List.replicate k (⟨0, 0, 0, 0, ⟨0, hn⟩⟩ : Ent n)) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, val, val_rep0 hn k, ev, bv]

/-- **Enumeration.** From the zero table, the odometer overflows within `F = (16n)^(4n)` increments and
visits the table of every machine. -/
theorem enum {n : Nat} (hn : 0 < n) :
    ends (zT n hn) ((16 * n) ^ (4 * n)) ∧
    ∀ M : Machine n, ∃ es ∈ orb (zT n hn) ((16 * n) ^ (4 * n)), ∃ h : es.length = 4 * n, decode (code es h) = M := by
  refine ⟨ends_of _ _ (by simp [zT, val_rep0]), fun M => ?_⟩
  obtain ⟨es, h, hM⟩ := machine_code M
  refine ⟨es, orb_cover es (val es) (zT n hn) _ ?_ (by simp [zT, h]) (by simp [zT, val_rep0]), h, hM⟩
  have := val_lt es; rw [h] at this; exact this

end DLBAParity.HwDec6.Loop

/-!
# S6U the brute force is correct: from the loop head of the zero table, the raw machine halts with
first cell `1` iff `HaltsWithin n (b + p0)`.  (`HaltBound` = DP-001, proved upstream, taken as a hypothesis.)
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4

theorem bf (hHB : Targets.HaltBound) {n : Nat} (hn : 0 < n) (N : Nat) (hN : 1 ≤ N) (b p0 k : Nat)
    (hp0 : 1 ≤ p0) (hp0' : p0 < 2 ^ (k + 1)) (hK : n * (n + 2) * 2 ^ n ≤ 2 ^ (k + 1)) :
    ∃ a T', Reach CM (cfg GOL (zT n hn) (List.replicate N 1) b p0 (k + 1) (bbStart n hn) 0)
        ⟨ix (.raw rZ), 0, a :: T'⟩ ∧ step CM ⟨ix (.raw rZ), 0, a :: T'⟩ = none ∧
      (a = 1 ↔ HaltsWithin n (b + p0)) := by
  obtain ⟨hends, hcov⟩ := enum hn
  obtain ⟨a, T', r, hs, hiff⟩ := codes hn N hN b p0 k hp0 hp0' _ (zT n hn) (by simp [zT]) hends
  refine ⟨a, T', r, hs, hiff.trans ⟨fun H => ?_, fun H => ?_⟩⟩
  · intro h M t ⟨ct, hr, hst⟩
    obtain ⟨es, hmem, hlen, hM⟩ := hcov M
    have hb := hHB n hn M t ⟨ct, hr, hst⟩
    subst hM
    exact H es hmem hlen t ct hr hst (by omega)
  · intro es _ hlen t ct hr hst _
    exact H hn _ t ⟨ct, hr, hst⟩

end DLBAParity.HwDec6.Loop

/-!
# S6U build, part 5: assembly — from `bS0` (pre-check passed) to the loop head `cfg GOL … 0`.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4 DLBAParity.HwDec6.Raw DLBAParity.HwDec6.Ins

/-! ## Arithmetic -/
theorem sq_le_pow' : ∀ d, (d + 4) * (d + 4) ≤ 2 ^ (d + 4)
  | 0 => by decide
  | d + 1 => by
    have ih := sq_le_pow' d
    rw [show d + 1 + 4 = (d + 4) + 1 by omega, Nat.pow_succ]
    have : (d + 4 + 1) * (d + 4 + 1) = (d + 4) * (d + 4) + 2 * (d + 4) + 1 := by
      rw [Nat.mul_succ, Nat.succ_mul]; omega
    have h2 : 4 * (d + 4) ≤ (d + 4) * (d + 4) := Nat.mul_le_mul_right _ (by omega)
    omega
theorem sq_le_pow (n : Nat) (hn : 4 ≤ n) : n * n ≤ 2 ^ n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 4 := ⟨n - 4, by omega⟩
  exact sq_le_pow' d
theorem W0_lt (n : Nat) (hn : 7 ≤ n) : 4 * (n * n) + 28 * n + 7 < 2 ^ (3 * n - 2) := by
  have h1 := sq_le_pow n (by omega)
  have h2 : 2 ^ (3 * n - 2) = 2 ^ n * 2 ^ (2 * n - 2) := by rw [← Nat.pow_add]; congr 1; omega
  have h3 : 2 ^ 12 ≤ 2 ^ (2 * n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h4 : 7 * n ≤ n * n := Nat.mul_le_mul_right n hn
  have h5 : 2 ^ n * 2 ^ 12 ≤ 2 ^ n * 2 ^ (2 * n - 2) := Nat.mul_le_mul_left _ h3
  omega
theorem poly_le' : ∀ d, (d + 7) * (d + 7) + 7 * (d + 7) + 2 ≤ 2 ^ (d + 7)
  | 0 => by decide
  | d + 1 => by
    have ih := poly_le' d
    have hs := sq_le_pow (d + 7) (by omega)
    rw [show d + 1 + 7 = (d + 7) + 1 by omega, Nat.pow_succ]
    have : (d + 7 + 1) * (d + 7 + 1) = (d + 7) * (d + 7) + 2 * (d + 7) + 1 := by
      rw [Nat.mul_succ, Nat.succ_mul]; omega
    have h2 : 7 * (d + 7) ≤ (d + 7) * (d + 7) := Nat.mul_le_mul_right _ (by omega)
    omega
theorem poly_le (n : Nat) (hn : 7 ≤ n) : n * n + 7 * n + 2 ≤ 2 ^ n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 7 := ⟨n - 7, by omega⟩
  exact poly_le' d
theorem F_le (n : Nat) (hn : 7 ≤ n) : 16 * (n * n) + 112 * n + 30 ≤ 2 ^ (n + 4) + 2 * n + 11 := by
  have := poly_le n hn
  rw [Nat.pow_add]; omega
theorem p0_lt (n : Nat) (hn : 7 ≤ n) : 16 * (n * n) + 112 * n + 30 < 2 ^ (3 * n) := by
  have := poly_le n hn
  have h2 : 2 ^ (3 * n) = 2 ^ n * 2 ^ (2 * n) := by rw [← Nat.pow_add]; congr 1; omega
  have h3 : 2 ^ 14 ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
  have h5 : 2 ^ n * 2 ^ 14 ≤ 2 ^ n * 2 ^ (2 * n) := Nat.mul_le_mul_left _ h3
  omega
theorem hK_le (n : Nat) (hn : 7 ≤ n) : n * (n + 2) * 2 ^ n ≤ 2 ^ (3 * n) := by
  have := poly_le n hn
  have h1 : n * (n + 2) ≤ 2 ^ (2 * n) := by
    have : 2 ^ n ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.mul_succ, Nat.mul_succ]; omega
  have h2 : 2 ^ (3 * n) = 2 ^ (2 * n) * 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
  rw [h2]; exact Nat.mul_le_mul_right _ h1

/-! ## The table and SIM normal forms -/
theorem entF_eq (n : Nat) (hn : 0 < n) (bar : Sym) :
    entM bar (⟨0, 0, 0, 0, ⟨0, hn⟩⟩ : Ent n) 0 = entF bar n := by
  simp [entM, edigM, ohm, entF, dg0, List.replicate]

theorem tblA_rep (n : Nat) (hn : 0 < n) : ∀ j k, 1 ≤ k → k + j ≤ 4 * n →
    tblA (List.replicate j (⟨0, 0, 0, 0, ⟨0, hn⟩⟩ : Ent n)) k 0 (4 * n) 0 = tblF n j
  | 0, k, _, _ => by simp [tblA, tblF]
  | j + 1, k, hk, hkj => by
    have h1 : (k == 0) = false := by simp; omega
    have h2 : (k == 4 * n) = false := by simp; omega
    have h3 : (if k = 4 * n then 0 else 0) = 0 := by split <;> rfl
    rw [List.replicate_succ, tblA, h1, h2, h3, barS_ff, entF_eq, tblA_rep n hn j (k + 1) (by omega) (by omega)]
    rfl

theorem tblQ_eq (n : Nat) (hn : 0 < n) : tblA (zT n hn) 0 0 (4 * n) 0 = tblQ n := by
  obtain ⟨k, hk⟩ : ∃ k, 4 * n = k + 1 := ⟨4 * n - 1, by omega⟩
  rw [zT, hk, List.replicate_succ, tblA]
  have h1 : ((0 : Nat) == 0) = true := rfl
  have h2 : ((0 : Nat) == k + 1) = false := rfl
  rw [h1, h2, barS_tf, show (if (0 : Nat) = k + 1 then 0 else 0) = 0 by rfl, entF_eq, ← hk,
    tblA_rep n hn k (0 + 1) (by omega) (by omega), tblQ, show 4 * n - 1 = k by omega]

/-! ## The logical tail: `MR.a` → `GOL` -/

theorem entF_len (bar : Sym) (n : Nat) (hn : 1 ≤ n) : (entF bar n).length = n + 5 := by
  simp [entF]; omega
theorem tblF_len (n : Nat) (hn : 1 ≤ n) : ∀ j, (tblF n j).length = j * (n + 5)
  | 0 => by simp [tblF]
  | j + 1 => by simp [tblF, entF_len sB n hn, tblF_len n hn j, Nat.succ_mul]; omega
theorem tblQ_len (n : Nat) (hn : 1 ≤ n) : (tblQ n).length = 4 * n * (n + 5) := by
  rw [tblQ, List.length_append, entF_len sBP n hn, tblF_len n hn]
  obtain ⟨k, hk⟩ : ∃ k, 4 * n = k + 1 := ⟨4 * n - 1, by omega⟩
  rw [show 4 * n - 1 = k by omega, hk, Nat.succ_mul]; omega

theorem entF_mem (bar : Sym) (n : Nat) (x : Sym) (hx : x ∈ entF bar n) : x = bar ∨ x = sD0 ∨ x = sD1 := by
  simp [entF] at hx; rcases hx with h | h | h | h <;> simp_all
theorem tblF_mem (n : Nat) : ∀ j, ∀ x ∈ tblF n j, x = sB ∨ x = sD0 ∨ x = sD1
  | 0 => by simp [tblF]
  | j + 1 => by
    intro x hx; simp only [tblF, List.mem_append] at hx
    rcases hx with hx | hx
    · exact entF_mem sB n x hx
    · exact tblF_mem n j x hx
theorem tblQ_mem (n : Nat) (x : Sym) (hx : x ∈ tblQ n) : isU x = true ∧ isHl x = false ∧ x ≠ sE := by
  simp only [tblQ, List.mem_append] at hx
  have : x = sBP ∨ x = sB ∨ x = sD0 ∨ x = sD1 := by
    rcases hx with hx | hx
    · rcases entF_mem sBP n x hx with h | h | h <;> simp [h]
    · rcases tblF_mem n _ x hx with h | h | h <;> simp [h]
  rcases this with rfl | rfl | rfl | rfl <;> decide

theorem rep_mem_U (k : Nat) (y : Sym) (hy : isU y = true ∧ isHl y = false ∧ y ≠ sE) :
    ∀ x ∈ List.replicate k y, isU x = true ∧ isHl x = false ∧ x ≠ sE := by
  intro x hx; rw [(List.mem_replicate.1 hx).2]; exact hy

theorem lay0 (n : Nat) : Lay (List.replicate n sD1) (tblQ n) (sD0 :: sD0 :: List.replicate n sD0) (List.replicate (3 * n) sD0) := by
  refine ⟨rep_mem_U n sD1 (by decide), tblQ_mem n, ?_, ?_⟩
  · intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | rfl | hx
    · decide
    · decide
    · rw [(List.mem_replicate.1 hx).2]; decide
  · intro x hx; rw [(List.mem_replicate.1 hx).2]; decide

/-- **Logical tail**: after QFIX, the march, `+2`, the SIM head mark, `GOL` on `L`. -/
theorem tail_build (n : Nat) (hn : 7 ≤ n) (T' : List Sym) (x : Sym)
    (hT : T' ++ [x] = List.replicate n sD1 ++ sH :: tblQ n) :
    LReach prog ⟨MR_a, sL :: T', x :: seqQT n [sE]⟩
      ⟨GOL, [], sL :: (List.replicate n sD1 ++ sH :: (tblQ n ++ sH :: (sD0 :: sM0 :: List.replicate n sD0 ++ sH ::
        (qreg (3 * n) (16 * (n * n) + 112 * n + 30) ++ sH :: (List.replicate (3 * n) sD0 ++ [sE])))))⟩ := by
  have hl := lay0 n
  have hK : 3 * n = (3 * n - 2) + 2 := by omega
  have hW0 : List.replicate n sD1 ++ sH :: tblQ n ++ seqQT n [sE] =
      Wl (List.replicate n sD1) (tblQ n) (sD0 :: sD0 :: List.replicate n sD0) (List.replicate (3 * n) sD0 ++ [sE])
        (3 * n - 2 + 2) (4 * 0) := by
    rw [seqQT_eq n (by omega), Wl, ← hK, Nat.mul_zero, qreg_zero]
    simp [List.replicate_succ]
  have r1 := toLeft wl_MRa lL_MRa (List.replicate n sD1 ++ sH :: tblQ n ++ seqQT n [sE]) (by
    intro y hy; rw [hW0] at hy; exact isU_nH_nL y (Wl_U hl _ _ y hy)) (sL :: T') (x :: seqQT n [sE]) (by
      rw [show sL :: T' ++ x :: seqQT n [sE] = sL :: ((T' ++ [x]) ++ seqQT n [sE]) by simp, hT]) (by simp)
  obtain ⟨V0, hV0⟩ : ∃ V0, List.replicate n sD1 ++ sH :: tblQ n ++ seqQT n [sE] = sD1 :: V0 := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact ⟨List.replicate n' sD1 ++ sH :: (tblQ (n' + 1) ++ seqQT (n' + 1) [sE]), by simp [List.replicate_succ]⟩
  have hlen : V0.length = 4 * (n * n) + 28 * n + 6 := by
    have := congrArg List.length hV0
    rw [seqQT_eq n (by omega)] at this
    simp [tblQ_len n (by omega)] at this
    rw [Nat.mul_add] at this
    have e : 4 * n * n = 4 * (n * n) := by rw [Nat.mul_assoc]
    omega
  rw [hV0] at r1 hW0
  obtain ⟨Y, x', r2, hY⟩ := march hl (3 * n - 2) _ [] V0 sD1 0 hlen (by have := W0_lt n hn; omega) (by simpa using hW0)
  have r3 := finish hl (3 * n - 2) (0 + (4 * (n * n) + 28 * n + 6) + 1) Y x' hY
  rw [← hK, show 4 * (0 + (4 * (n * n) + 28 * n + 6) + 1) + 2 = 16 * (n * n) + 112 * n + 30 by omega] at r3
  exact r1.trans (r2.trans r3)

/-! ## Assembly -/

theorem cfg0_eq (n : Nat) (hn : 0 < n) (b p0 K : Nat) :
    cfg GOL (zT n hn) (List.replicate n 1) b p0 K (bbStart n hn) 0 =
      emb (List.replicate n 1 ++ 0 :: List.replicate b 1)
        ⟨GOL, [], sL :: (List.replicate n sD1 ++ sH :: (tblQ n ++ sH :: (sD0 :: sM0 :: List.replicate n sD0 ++ sH ::
          (qreg K p0 ++ sH :: (List.replicate K sD0 ++ [sE])))))⟩ := by
  have hz : (zT n hn).length = 4 * n := by simp [zT]
  simp only [cfg, rawA, mL, mE, qv, hd, body, bbStart, hz, Nat.zero_le, ite_true, Nat.min_def, Nat.sub_zero,
    Nat.mul_zero, tblQ_eq n hn, simS_start n hn, qreg_zero]
  simp

/-- **The build**: pre-check passed (`bS0`, input restored) → the loop head on the first code. -/
theorem build (n R : Nat) (hn : 7 ≤ n) (hR : 2 ^ (n + 4) + 2 * n + 11 ≤ R) :
    Reach CM ⟨RS rbS0, n + R + 1, Iin n R⟩
      (cfg GOL (zT n (by omega)) (List.replicate n 1) (R - (16 * (n * n) + 112 * n + 30))
        (16 * (n * n) + 112 * n + 30) (3 * n) (bbStart n (by omega)) 0) := by
  have hF := F_le n hn
  generalize hb : R - (16 * (n * n) + 112 * n + 30) = b
  have r1 := seed n R (by omega)
  have r2 := growN n R (by omega) (by omega)
  have e2 : R - 6 - 4 * n = ((b + 4) + n * (4 * (4 * n + 20))) + 4 * (7 * n + 5) := by
    have : n * (4 * (4 * n + 20)) = 16 * (n * n) + 80 * n := by
      rw [Nat.mul_comm n, Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc]; omega
    omega
  rw [e2, rep_split] at r2
  have r3 := phaseQ n (by omega) (List.replicate n 1 ++ 0 :: List.replicate ((b + 4) + n * (4 * (4 * n + 20))) 1)
  have r4 := phaseTB n (by omega) (b + 4)
  rw [rep_split (List.replicate n 1) b 1] at r4
  obtain ⟨c, hc, r5⟩ := phaseHH n (by omega) (List.replicate n 1 ++ 0 :: List.replicate b 1)
  obtain ⟨T', x, r6, hT⟩ := phaseQF n (by omega) c hc
  have r7 := LReach.comp (r6.trans (tail_build n hn T' x hT)) (List.replicate n 1 ++ 0 :: List.replicate b 1)
  rw [cfg0_eq]
  exact r1.trans (r2.trans (r3.trans (r4.trans (r5.trans r7))))

end DLBAParity.HwDec6.Loop

/-!
# S6U: transfer of runs along a state map (machine extension / renumbering), generic.
-/
namespace DLBAParity.HwDec6.Xfer
open DLBAParity.HwDec4

section
variable {q q' : Nat} {M : Machine q} {M' : Machine q'} {f : Fin q → Fin q'}

def fC (f : Fin q → Fin q') (c : Config q) : Config q' := ⟨f c.state, c.head, c.tape⟩

def Hom (M : Machine q) (M' : Machine q') (f : Fin q → Fin q') (good : Fin q → Prop) : Prop :=
  ∀ i, good i → ∀ x, M'.δ (f i) x = (M.δ i x).map (fun y => (f y.1, y.2.1, y.2.2))

theorem step_hom {good : Fin q → Prop} (hg : Hom M M' f good) (c : Config q) (hc : good c.state) :
    step M' (fC f c) = (step M c).map (fC f) := by
  obtain ⟨st, hd, tp⟩ := c
  have hδ := hg st hc (read (⟨st, hd, tp⟩ : Config q))
  show step M' ⟨f st, hd, tp⟩ = (step M ⟨st, hd, tp⟩).map (fC f)
  have hr : read (⟨f st, hd, tp⟩ : Config q') = read (⟨st, hd, tp⟩ : Config q) := rfl
  simp only [step, hr, hδ]
  cases M.δ st (read (⟨st, hd, tp⟩ : Config q)) with
  | none => rfl
  | some y =>
    obtain ⟨s, w, d⟩ := y
    cases read (⟨st, hd, tp⟩ : Config q) <;> cases w <;> cases d <;> simp [fC] <;> split <;> simp [fC]

theorem reach_hom {good : Fin q → Prop} (hg : Hom M M' f good) (hbad : ∀ i, ¬ good i → ∀ x, M.δ i x = none) :
    ∀ k (a b : Config q), run M k a = some b → Reach M' (fC f a) (fC f b)
  | 0, a, b, h => by simp [run] at h; subst h; exact Reach.refl _ _
  | k + 1, a, b, h => by
    simp only [run] at h
    cases hs : step M a with
    | none => rw [hs] at h; simp at h
    | some a' =>
      rw [hs] at h
      have hgood : good a.state := by
        refine Classical.byContradiction fun hn => ?_
        have : step M a = none := by simp [step, hbad _ hn]
        rw [this] at hs; simp at hs
      have h1 : step M' (fC f a) = some (fC f a') := by rw [step_hom hg a hgood, hs]; rfl
      exact Reach.step_trans h1 (reach_hom hg hbad k a' b (by simpa using h))

theorem Reach.hom {good : Fin q → Prop} (hg : Hom M M' f good) (hbad : ∀ i, ¬ good i → ∀ x, M.δ i x = none)
    {a b : Config q} (h : Reach M a b) : Reach M' (fC f a) (fC f b) := by
  obtain ⟨k, hk⟩ := h; exact reach_hom hg hbad k a b hk

theorem halt_hom {good : Fin q → Prop} (hg : Hom M M' f good) (c : Config q) (hc : good c.state)
    (h : step M c = none) : step M' (fC f c) = none := by
  rw [step_hom hg c hc, h]; rfl

end
end DLBAParity.HwDec6.Xfer
