import DLBAProofs.HwDecS4Cycle

/-!
# S6U build: generic logical insertion routines (INS, INSM, MA) over any program `P`.
-/
namespace DLBAParity.HwDec6.Ins
open DLBAParity.HwDec6 DLBAParity.HwDec6.Loop

def isN (x : Sym) : Bool := x == sD1 || x == sM1

section gen
variable {p' m' : Nat} {P : Prog p' m'}

/-- A step left from `z` into `v`, then `v` walks left over `N'`; ends on `x`. -/
theorem stepWalkL {c v : Fin p'} {z z' x : Sym} (hc : P.δL c z = .go v z' .L)
    (hv : ∀ y, isN y = true → P.δL v y = .go v y .L) (ls : List Sym) :
    ∀ (N' rs : List Sym), (∀ y ∈ N', isN y = true) →
      LReach P ⟨c, ls ++ x :: N', z :: rs⟩ ⟨v, ls, x :: N' ++ z' :: rs⟩ := by
  intro N' rs hN
  rcases List.eq_nil_or_concat N' with h0 | ⟨N'', y, rfl⟩
  · subst h0
    have := lstepL (ls := ls) (x := x) (rs := rs) hc
    simpa using LReach.of_step this
  · have s1 := lstepL (ls := ls ++ x :: N'') (x := y) (rs := rs) hc
    have w := lwalkL (P := P) (f := id) ls x N''.reverse (z' :: rs) y (by
      intro w hw
      apply hv
      simp only [List.mem_cons, List.mem_reverse] at hw
      rcases hw with rfl | hw
      · exact hN _ (by simp)
      · exact hN _ (by simp [hw]))
    simp only [List.reverse_reverse, List.map_id] at w
    refine LReach.step_trans (by simpa using s1) ?_
    simpa using w

/-- From an `N` digit (or `L` itself, `N1 = []` and head on `L`), walk left to `L`. -/
theorem toL {a : Fin p'} (ha : ∀ y, isN y = true → P.δL a y = .go a y .L) (ls N1 : List Sym) (y : Sym)
    (hy : isN y = true) (rs : List Sym) (hN : ∀ z ∈ N1, isN z = true) :
    LReach P ⟨a, ls ++ sL :: N1, y :: rs⟩ ⟨a, ls, sL :: N1 ++ y :: rs⟩ := by
  have w := lwalkL (P := P) (f := id) ls sL N1.reverse rs y (by
    intro w hw
    apply ha
    simp only [List.mem_cons, List.mem_reverse] at hw
    rcases hw with rfl | hw
    · exact hy
    · exact hN _ hw)
  simp only [List.reverse_reverse, List.map_id] at w
  simpa using w

/-- A named symbol that is not an `N` digit. -/
def isO (x : Sym) : Bool := isN x == false && x.val != 10 && x.val != 11

/-- The scan part of an insertion: `a` walks left to `L`, `w` walks right over `N` to the first other
symbol, `c` takes over on the last `N` digit. -/
structure ScanSpec (a w c : Fin p') : Prop where
  aN : ∀ y, isN y = true → P.δL a y = .go a y .L
  aL : P.δL a sL = .go w sL .R
  wN : ∀ y, isN y = true → P.δL w y = .go w y .R
  wO : ∀ y, isO y = true → P.δL w y = .go c y .L

/-- The write part: `c` on an `N` digit `z` writes `X`, `v` walks to `L` (→ `D1`), `e` turns `Em` into `L`. -/
structure TailSpec (c v e cont : Fin p') (z X : Sym) : Prop where
  cz : P.δL c z = .go v X .L
  vN : ∀ y, isN y = true → P.δL v y = .go v y .L
  vL : P.δL v sL = .go e sD1 .L
  eE : P.δL e sEm = .go cont sL .R

/-- Head on `L` or on an `N` digit. -/
def atN (s : Fin p') (E N rest : List Sym) (c : LConf p') : Prop :=
  c = ⟨s, E, sL :: N ++ rest⟩ ∨ ∃ N1 y N2, N = N1 ++ y :: N2 ∧ c = ⟨s, E ++ sL :: N1, y :: N2 ++ rest⟩

theorem toLA {a : Fin p'} (ha : ∀ y, isN y = true → P.δL a y = .go a y .L) (E N rest : List Sym)
    (hN : ∀ y ∈ N, isN y = true) (c : LConf p') (hc : atN a E N rest c) :
    LReach P c ⟨a, E, sL :: N ++ rest⟩ := by
  rcases hc with rfl | ⟨N1, y, N2, rfl, rfl⟩
  · exact LReach.refl _ _
  · have := toL ha E N1 y (hN y (by simp)) (N2 ++ rest) (fun z hz => hN z (by simp [hz]))
    simpa using this

theorem scan {a w c : Fin p'} (h : ScanSpec (P := P) a w c) (E N' : List Sym) (z r0 : Sym) (rest : List Sym)
    (hN : ∀ y ∈ N', isN y = true) (hz : isN z = true) (hr0 : isO r0 = true) :
    LReach P ⟨a, E, sL :: (N' ++ [z]) ++ r0 :: rest⟩ ⟨c, E ++ sL :: N', z :: r0 :: rest⟩ := by
  have s1 := lstepR (P := P) (ls := E) (rs := (N' ++ [z]) ++ r0 :: rest) h.aL
  have w1 := lwalkR (P := P) (s := w) (f := id) (N' ++ [z]) (E ++ [sL]) (r0 :: rest) (by
    intro y hy; apply h.wN; simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact hN y hy
    · exact hz)
  have s2 := lstepL (P := P) (ls := E ++ [sL] ++ N') (x := z) (rs := rest) (h.wO r0 hr0)
  refine LReach.step_trans s1 ?_
  refine (by simpa using w1 : LReach P _ _).trans ?_
  exact LReach.of_step (by simpa using s2)

theorem tail {c v e cont : Fin p'} {z X : Sym} (h : TailSpec (P := P) c v e cont z X) (E N' rs : List Sym)
    (hN : ∀ y ∈ N', isN y = true) :
    LReach P ⟨c, E ++ [sEm] ++ sL :: N', z :: rs⟩ ⟨cont, E ++ [sL], sD1 :: N' ++ X :: rs⟩ := by
  have s3 := stepWalkL (P := P) h.cz h.vN (E ++ [sEm]) N' rs hN (x := sL)
  have s4 := lstepL (P := P) (ls := E) (x := sEm) (rs := N' ++ X :: rs) h.vL
  have s5 := lstepR (P := P) (ls := E) (rs := sD1 :: N' ++ X :: rs) h.eE
  refine (by simpa using s3 : LReach P _ _).trans ?_
  refine LReach.step_trans (by simpa using s4) ?_
  exact LReach.of_step (by simpa using s5)

/-- **INS** (unconditional), from any head position on `L`/`N`. -/
theorem insA {a w c v e cont : Fin p'} {X : Sym} (hs : ScanSpec (P := P) a w c)
    (ht : ∀ z, isN z = true → TailSpec (P := P) c v e cont z X) (E N : List Sym) (r0 : Sym) (rest : List Sym)
    (hN : ∀ y ∈ N, isN y = true) (hne : N ≠ []) (hr0 : isO r0 = true) (c0 : LConf p')
    (hc : atN a (E ++ [sEm]) N (r0 :: rest) c0) :
    ∃ N', N = N' ++ [N.getLast hne] ∧
      LReach P c0 ⟨cont, E ++ [sL], sD1 :: N' ++ X :: r0 :: rest⟩ := by
  obtain ⟨N', z, hNz⟩ : ∃ N' z, N = N' ++ [z] := by
    rcases List.eq_nil_or_concat N with h | ⟨N', z, h⟩
    · exact absurd h hne
    · exact ⟨N', z, by simpa using h⟩
  subst hNz
  have hz : isN z = true := hN z (by simp)
  have hN' : ∀ y ∈ N', isN y = true := fun y hy => hN y (by simp [hy])
  refine ⟨N', by simp, ?_⟩
  have r1 := toLA hs.aN (E ++ [sEm]) (N' ++ [z]) (r0 :: rest) hN c0 hc
  have r2 := scan hs (E ++ [sEm]) N' z r0 rest hN' hz hr0
  have r3 := tail (ht z hz) E N' (r0 :: rest) hN'
  exact r1.trans ((by simpa using r2 : LReach P _ _).trans r3)

structure MASpec (a m nxt : Fin p') : Prop where
  aN : ∀ y, isN y = true → P.δL a y = .go a y .L
  aL : P.δL a sL = .go m sL .R
  mD : P.δL m sD1 = .go m sM1 .R
  mO : ∀ y, isO y = true → P.δL m y = .go nxt y .L

theorem rep_N (k : Nat) (x : Sym) (hx : isN x = true) : ∀ y ∈ List.replicate k x, isN y = true := by
  intro y hy; rw [(List.mem_replicate.1 hy).2]; exact hx

/-- **MA**: mark all of `N = D1^n`; ends on the last digit. -/
theorem markall {a m nxt : Fin p'} (h : MASpec (P := P) a m nxt) (E : List Sym) (n : Nat) (hn : 1 ≤ n) (r0 : Sym)
    (rest : List Sym) (hr0 : isO r0 = true) (c0 : LConf p') (hc : atN a E (List.replicate n sD1) (r0 :: rest) c0) :
    LReach P c0 ⟨nxt, E ++ sL :: List.replicate (n - 1) sM1, sM1 :: r0 :: rest⟩ := by
  have r1 := toLA h.aN E _ _ (rep_N n sD1 rfl) c0 hc
  have s1 := lstepR (P := P) (ls := E) (rs := List.replicate n sD1 ++ r0 :: rest) h.aL
  have w1 := lwalkR (P := P) (s := m) (f := fun _ => sM1) (List.replicate n sD1) (E ++ [sL]) (r0 :: rest) (by
    intro y hy; rw [(List.mem_replicate.1 hy).2]; exact h.mD)
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have s2 := lstepL (P := P) (ls := E ++ [sL] ++ List.replicate n' sM1) (x := sM1) (rs := rest) (h.mO r0 hr0)
  refine r1.trans (LReach.step_trans s1 ?_)
  refine (by simpa [List.map_replicate] using w1 : LReach P _ _).trans ?_
  have e : List.replicate (n' + 1) sM1 = List.replicate n' sM1 ++ [sM1] := List.replicate_succ' ..
  rw [e]
  exact LReach.of_step (by simpa using s2)

structure InsMSpec (a w c v e nxt : Fin p') (X : Sym) : Prop where
  sc : ScanSpec (P := P) a w c
  tl : TailSpec (P := P) c v e a sM1 X
  dn : P.δL c sD1 = .go nxt sD1 .L

theorem T_cons (X r0 : Sym) (rest : List Sym) (hX : isO X = true) (hr0 : isO r0 = true) (k : Nat) :
    ∃ f rs', List.replicate k X ++ r0 :: rest = f :: rs' ∧ isO f = true := by
  cases k with
  | zero => exact ⟨r0, rest, rfl, hr0⟩
  | succ k => exact ⟨X, List.replicate k X ++ r0 :: rest, by simp [List.replicate_succ], hX⟩

theorem NN (k j : Nat) : ∀ y ∈ List.replicate k sD1 ++ List.replicate j sM1, isN y = true := by
  intro y hy; simp only [List.mem_append] at hy
  rcases hy with hy | hy
  · exact rep_N k sD1 rfl y hy
  · exact rep_N j sM1 rfl y hy

theorem insm_loop {a w c v e nxt : Fin p'} {X : Sym} (h : InsMSpec (P := P) a w c v e nxt X) (E : List Sym) (n : Nat)
    (r0 : Sym) (rest : List Sym) (hr0 : isO r0 = true) (hX : isO X = true) :
    ∀ j k, j + k = n → 1 ≤ n → ∀ c0, atN a (E ++ List.replicate j sEm) (List.replicate k sD1 ++ List.replicate j sM1)
      (List.replicate k X ++ r0 :: rest) c0 →
      ∃ c', atN nxt E (List.replicate n sD1) (List.replicate n X ++ r0 :: rest) c' ∧ LReach P c0 c'
  | 0, k, hjk, hn, c0, hc => by
    simp only [List.replicate_zero, List.append_nil, Nat.zero_add] at hc hjk
    subst hjk
    have r1 := toLA h.sc.aN E _ _ (rep_N k sD1 rfl) c0 hc
    obtain ⟨f, rs', ef, hf⟩ := T_cons X r0 rest hX hr0 k
    rw [ef] at r1 ⊢
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have r2 := scan h.sc E (List.replicate k' sD1) sD1 f rs' (rep_N k' sD1 rfl) rfl hf
    have r1' : LReach P c0 ⟨a, E, sL :: (List.replicate k' sD1 ++ [sD1]) ++ f :: rs'⟩ := by
      simpa [List.replicate_succ'] using r1
    have r12 := r1'.trans r2
    rcases k' with _ | k''
    · have s3 := lstepL (P := P) (ls := E) (x := sL) (rs := f :: rs') h.dn
      exact ⟨_, Or.inl rfl, r12.trans (LReach.of_step (by simpa using s3))⟩
    · have s3 := lstepL (P := P) (ls := E ++ sL :: List.replicate k'' sD1) (x := sD1) (rs := f :: rs') h.dn
      refine ⟨_, Or.inr ⟨List.replicate k'' sD1, sD1, [sD1], by simp [List.replicate_succ'], rfl⟩, r12.trans ?_⟩
      exact LReach.of_step (by simpa [List.replicate_succ'] using s3)
  | j + 1, k, hjk, hn, c0, hc => by
    have r1 := toLA h.sc.aN _ _ _ (NN k (j + 1)) c0 hc
    obtain ⟨f, rs', ef, hf⟩ := T_cons X r0 rest hX hr0 k
    have r2 := scan h.sc (E ++ List.replicate (j + 1) sEm) (List.replicate k sD1 ++ List.replicate j sM1) sM1 f rs'
      (NN k j) rfl hf
    have r3 := tail h.tl (E ++ List.replicate j sEm) (List.replicate k sD1 ++ List.replicate j sM1)
      (f :: rs') (NN k j)
    obtain ⟨c', hc', r4⟩ := insm_loop h E n r0 rest hr0 hX j (k + 1) (by omega) hn
      ⟨a, E ++ List.replicate j sEm ++ [sL], sD1 :: (List.replicate k sD1 ++ List.replicate j sM1) ++
        X :: (List.replicate k X ++ r0 :: rest)⟩ (by
        right
        refine ⟨[], sD1, List.replicate k sD1 ++ List.replicate j sM1, by simp [List.replicate_succ], ?_⟩
        simp [List.replicate_succ])
    refine ⟨c', hc', r1.trans ?_⟩
    have e1 : List.replicate k sD1 ++ List.replicate (j + 1) sM1 = (List.replicate k sD1 ++ List.replicate j sM1) ++ [sM1] := by
      simp [List.replicate_succ']
    have e2 : E ++ List.replicate (j + 1) sEm = (E ++ List.replicate j sEm) ++ [sEm] := by simp [List.replicate_succ']
    rw [e1, ef]
    refine (by simpa using r2 : LReach P _ _).trans ?_
    refine (by simpa [List.replicate_succ'] using r3 : LReach P _ _).trans ?_
    rw [ef] at r4
    simpa using r4

/-- **NTIMES(X)**: `n` copies of `X` inserted right after `N`. -/
theorem ntimes {a m Ia Iw Ic Iv Ie nxt : Fin p'} {X : Sym} (hma : MASpec (P := P) a m Ia)
    (hi : InsMSpec (P := P) Ia Iw Ic Iv Ie nxt X) (E : List Sym) (n : Nat) (hn : 1 ≤ n) (r0 : Sym) (rest : List Sym)
    (hr0 : isO r0 = true) (hX : isO X = true) (c0 : LConf p')
    (hc : atN a (E ++ List.replicate n sEm) (List.replicate n sD1) (r0 :: rest) c0) :
    ∃ c', atN nxt E (List.replicate n sD1) (List.replicate n X ++ r0 :: rest) c' ∧ LReach P c0 c' := by
  have r1 := markall hma (E ++ List.replicate n sEm) n hn r0 rest hr0 c0 hc
  obtain ⟨c', hc', r2⟩ := insm_loop hi E n r0 rest hr0 hX n 0 (by omega) hn
    ⟨Ia, E ++ List.replicate n sEm ++ sL :: List.replicate (n - 1) sM1, sM1 :: r0 :: rest⟩ (by
    right
    refine ⟨List.replicate (n - 1) sM1, sM1, [], ?_, by simp⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [List.replicate_succ'])
  exact ⟨c', hc', r1.trans r2⟩

/-- **INS(X)** in item form. -/
theorem ins1 {a w c v e nxt : Fin p'} {X : Sym} (hs : ScanSpec (P := P) a w c)
    (ht : ∀ z, isN z = true → TailSpec (P := P) c v e nxt z X) (E : List Sym) (n : Nat) (hn : 1 ≤ n) (r0 : Sym)
    (rest : List Sym) (hr0 : isO r0 = true) (c0 : LConf p')
    (hc : atN a (E ++ List.replicate 1 sEm) (List.replicate n sD1) (r0 :: rest) c0) :
    ∃ c', atN nxt E (List.replicate n sD1) (List.replicate 1 X ++ r0 :: rest) c' ∧ LReach P c0 c' := by
  have hne : List.replicate n sD1 ≠ [] := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp [List.replicate_succ]
  obtain ⟨N', hN', r⟩ := insA hs ht E (List.replicate n sD1) r0 rest (rep_N n sD1 rfl) hne hr0 c0 (by simpa using hc)
  refine ⟨_, ?_, r⟩
  right
  refine ⟨[], sD1, N', ?_, by simp⟩
  have hl : (List.replicate n sD1).getLast hne = sD1 := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp
  rw [hl] at hN'
  have hlen := congrArg List.length hN'
  simp at hlen
  have : N' = List.replicate (n - 1) sD1 := by
    apply List.eq_replicate_iff.2
    refine ⟨by omega, fun b hb => ?_⟩
    have : b ∈ List.replicate n sD1 := by rw [hN']; simp [hb]
    exact (List.mem_replicate.1 this).2
  subst this
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp [List.replicate_succ]

theorem cons_rep_pred (X : Sym) (n : Nat) (hn : 1 ≤ n) (L : List Sym) :
    List.replicate n X ++ L = X :: (List.replicate (n - 1) X ++ L) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp [List.replicate_succ]

theorem ntimes' {a m Ia Iw Ic Iv Ie nxt : Fin p'} {X : Sym} (hma : MASpec (P := P) a m Ia)
    (hi : InsMSpec (P := P) Ia Iw Ic Iv Ie nxt X) (E : List Sym) (n : Nat) (hn : 1 ≤ n) (r0 : Sym) (rest : List Sym)
    (hr0 : isO r0 = true) (hX : isO X = true) (c0 : LConf p')
    (hc : atN a (E ++ List.replicate n sEm) (List.replicate n sD1) (r0 :: rest) c0) :
    ∃ c', atN nxt E (List.replicate n sD1) (X :: (List.replicate (n - 1) X ++ r0 :: rest)) c' ∧ LReach P c0 c' := by
  rw [← cons_rep_pred X n hn]; exact ntimes hma hi E n hn r0 rest hr0 hX c0 hc

theorem ins1' {a w c v e nxt : Fin p'} {X : Sym} (hs : ScanSpec (P := P) a w c)
    (ht : ∀ z, isN z = true → TailSpec (P := P) c v e nxt z X) (E : List Sym) (n : Nat) (hn : 1 ≤ n) (r0 : Sym)
    (rest : List Sym) (hr0 : isO r0 = true) (c0 : LConf p')
    (hc : atN a (E ++ List.replicate 1 sEm) (List.replicate n sD1) (r0 :: rest) c0) :
    ∃ c', atN nxt E (List.replicate n sD1) (X :: (List.replicate (1 - 1) X ++ r0 :: rest)) c' ∧ LReach P c0 c' := by
  simpa using ins1 hs ht E n hn r0 rest hr0 c0 hc

theorem isN_cases (z : Sym) (h : isN z = true) : z = sD1 ∨ z = sM1 := by
  revert z h; decide

end gen
end DLBAParity.HwDec6.Ins

/-! # S6U build sequences (GENERATED by py/s6seqgen.py; do not edit) -/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec6.Ins

theorem rep_app_assoc (X : List Sym) (a b : Nat) (x : Sym) :
    (X ++ List.replicate a x) ++ List.replicate b x = X ++ List.replicate (a + b) x := by
  rw [List.append_assoc, List.replicate_append_replicate]
theorem rep_eq_count (X : List Sym) (a b : Nat) (x : Sym) (h : a = b) :
    X ++ List.replicate a x = X ++ List.replicate b x := by rw [h]

theorem Q0_ma : MASpec (P := prog) Q0_a Q0_m Q0_I_a := by constructor <;> decide
theorem Q0_im : InsMSpec (P := prog) Q0_I_a Q0_I_w Q0_I_c Q0_I_v Q0_I_e Q1_a sD0 :=
  ⟨by constructor <;> decide, by constructor <;> decide, by decide⟩
theorem Q1_ma : MASpec (P := prog) Q1_a Q1_m Q1_I_a := by constructor <;> decide
theorem Q1_im : InsMSpec (P := prog) Q1_I_a Q1_I_w Q1_I_c Q1_I_v Q1_I_e Q2_a sD0 :=
  ⟨by constructor <;> decide, by constructor <;> decide, by decide⟩
theorem Q2_ma : MASpec (P := prog) Q2_a Q2_m Q2_I_a := by constructor <;> decide
theorem Q2_im : InsMSpec (P := prog) Q2_I_a Q2_I_w Q2_I_c Q2_I_v Q2_I_e Q3_a sD0 :=
  ⟨by constructor <;> decide, by constructor <;> decide, by decide⟩
theorem Q3_sc : ScanSpec (P := prog) Q3_a Q3_w Q3_c := by constructor <;> decide
theorem Q3_tl : ∀ z, isN z = true → TailSpec (P := prog) Q3_c Q3_v Q3_e Q4_a z sH := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem Q4_ma : MASpec (P := prog) Q4_a Q4_m Q4_I_a := by constructor <;> decide
theorem Q4_im : InsMSpec (P := prog) Q4_I_a Q4_I_w Q4_I_c Q4_I_v Q4_I_e Q5_a sD0 :=
  ⟨by constructor <;> decide, by constructor <;> decide, by decide⟩
theorem Q5_ma : MASpec (P := prog) Q5_a Q5_m Q5_I_a := by constructor <;> decide
theorem Q5_im : InsMSpec (P := prog) Q5_I_a Q5_I_w Q5_I_c Q5_I_v Q5_I_e Q6_a sD0 :=
  ⟨by constructor <;> decide, by constructor <;> decide, by decide⟩
theorem Q6_ma : MASpec (P := prog) Q6_a Q6_m Q6_I_a := by constructor <;> decide
theorem Q6_im : InsMSpec (P := prog) Q6_I_a Q6_I_w Q6_I_c Q6_I_v Q6_I_e Q7_a sD0 :=
  ⟨by constructor <;> decide, by constructor <;> decide, by decide⟩
theorem Q7_sc : ScanSpec (P := prog) Q7_a Q7_w Q7_c := by constructor <;> decide
theorem Q7_tl : ∀ z, isN z = true → TailSpec (P := prog) Q7_c Q7_v Q7_e Q8_a z sH := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem Q8_ma : MASpec (P := prog) Q8_a Q8_m Q8_I_a := by constructor <;> decide
theorem Q8_im : InsMSpec (P := prog) Q8_I_a Q8_I_w Q8_I_c Q8_I_v Q8_I_e Q9_a sD0 :=
  ⟨by constructor <;> decide, by constructor <;> decide, by decide⟩
theorem Q9_sc : ScanSpec (P := prog) Q9_a Q9_w Q9_c := by constructor <;> decide
theorem Q9_tl : ∀ z, isN z = true → TailSpec (P := prog) Q9_c Q9_v Q9_e Q10_a z sD0 := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem Q10_sc : ScanSpec (P := prog) Q10_a Q10_w Q10_c := by constructor <;> decide
theorem Q10_tl : ∀ z, isN z = true → TailSpec (P := prog) Q10_c Q10_v Q10_e Q11_a z sD0 := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem Q11_sc : ScanSpec (P := prog) Q11_a Q11_w Q11_c := by constructor <;> decide
theorem Q11_tl : ∀ z, isN z = true → TailSpec (P := prog) Q11_c Q11_v Q11_e TBx z sH := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide

theorem TB0_ma : MASpec (P := prog) TB0_a TB0_m TB0_I_a := by constructor <;> decide
theorem TB0_im : InsMSpec (P := prog) TB0_I_a TB0_I_w TB0_I_c TB0_I_v TB0_I_e TB1_a sD0 :=
  ⟨by constructor <;> decide, by constructor <;> decide, by decide⟩
theorem TB1_sc : ScanSpec (P := prog) TB1_a TB1_w TB1_c := by constructor <;> decide
theorem TB1_tl : ∀ z, isN z = true → TailSpec (P := prog) TB1_c TB1_v TB1_e TB2_a z sD0 := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem TB2_sc : ScanSpec (P := prog) TB2_a TB2_w TB2_c := by constructor <;> decide
theorem TB2_tl : ∀ z, isN z = true → TailSpec (P := prog) TB2_c TB2_v TB2_e TB3_a z sD0 := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem TB3_sc : ScanSpec (P := prog) TB3_a TB3_w TB3_c := by constructor <;> decide
theorem TB3_tl : ∀ z, isN z = true → TailSpec (P := prog) TB3_c TB3_v TB3_e TB4_a z sD0 := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem TB4_sc : ScanSpec (P := prog) TB4_a TB4_w TB4_c := by constructor <;> decide
theorem TB4_tl : ∀ z, isN z = true → TailSpec (P := prog) TB4_c TB4_v TB4_e TB5_a z sD0 := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem TB5_sc : ScanSpec (P := prog) TB5_a TB5_w TB5_c := by constructor <;> decide
theorem TB5_tl : ∀ z, isN z = true → TailSpec (P := prog) TB5_c TB5_v TB5_e TB6_a z sB := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem TB6_ma : MASpec (P := prog) TB6_a TB6_m TB6_I_a := by constructor <;> decide
theorem TB6_im : InsMSpec (P := prog) TB6_I_a TB6_I_w TB6_I_c TB6_I_v TB6_I_e TB7_a sD0 :=
  ⟨by constructor <;> decide, by constructor <;> decide, by decide⟩
theorem TB7_sc : ScanSpec (P := prog) TB7_a TB7_w TB7_c := by constructor <;> decide
theorem TB7_tl : ∀ z, isN z = true → TailSpec (P := prog) TB7_c TB7_v TB7_e TB8_a z sD0 := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem TB8_sc : ScanSpec (P := prog) TB8_a TB8_w TB8_c := by constructor <;> decide
theorem TB8_tl : ∀ z, isN z = true → TailSpec (P := prog) TB8_c TB8_v TB8_e TB9_a z sD0 := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem TB9_sc : ScanSpec (P := prog) TB9_a TB9_w TB9_c := by constructor <;> decide
theorem TB9_tl : ∀ z, isN z = true → TailSpec (P := prog) TB9_c TB9_v TB9_e TB10_a z sD0 := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem TB10_sc : ScanSpec (P := prog) TB10_a TB10_w TB10_c := by constructor <;> decide
theorem TB10_tl : ∀ z, isN z = true → TailSpec (P := prog) TB10_c TB10_v TB10_e TB11_a z sD0 := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem TB11_sc : ScanSpec (P := prog) TB11_a TB11_w TB11_c := by constructor <;> decide
theorem TB11_tl : ∀ z, isN z = true → TailSpec (P := prog) TB11_c TB11_v TB11_e TB12_a z sB := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem TB12_ma : MASpec (P := prog) TB12_a TB12_m TB12_I_a := by constructor <;> decide
theorem TB12_im : InsMSpec (P := prog) TB12_I_a TB12_I_w TB12_I_c TB12_I_v TB12_I_e TB13_a sD0 :=
  ⟨by constructor <;> decide, by constructor <;> decide, by decide⟩
theorem TB13_sc : ScanSpec (P := prog) TB13_a TB13_w TB13_c := by constructor <;> decide
theorem TB13_tl : ∀ z, isN z = true → TailSpec (P := prog) TB13_c TB13_v TB13_e TB14_a z sD0 := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem TB14_sc : ScanSpec (P := prog) TB14_a TB14_w TB14_c := by constructor <;> decide
theorem TB14_tl : ∀ z, isN z = true → TailSpec (P := prog) TB14_c TB14_v TB14_e TB15_a z sD0 := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem TB15_sc : ScanSpec (P := prog) TB15_a TB15_w TB15_c := by constructor <;> decide
theorem TB15_tl : ∀ z, isN z = true → TailSpec (P := prog) TB15_c TB15_v TB15_e TB16_a z sD0 := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem TB16_sc : ScanSpec (P := prog) TB16_a TB16_w TB16_c := by constructor <;> decide
theorem TB16_tl : ∀ z, isN z = true → TailSpec (P := prog) TB16_c TB16_v TB16_e TB17_a z sD0 := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem TB17_sc : ScanSpec (P := prog) TB17_a TB17_w TB17_c := by constructor <;> decide
theorem TB17_tl : ∀ z, isN z = true → TailSpec (P := prog) TB17_c TB17_v TB17_e TB18_a z sB := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem TB18_ma : MASpec (P := prog) TB18_a TB18_m TB18_I_a := by constructor <;> decide
theorem TB18_im : InsMSpec (P := prog) TB18_I_a TB18_I_w TB18_I_c TB18_I_v TB18_I_e TB19_a sD0 :=
  ⟨by constructor <;> decide, by constructor <;> decide, by decide⟩
theorem TB19_sc : ScanSpec (P := prog) TB19_a TB19_w TB19_c := by constructor <;> decide
theorem TB19_tl : ∀ z, isN z = true → TailSpec (P := prog) TB19_c TB19_v TB19_e TB20_a z sD0 := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem TB20_sc : ScanSpec (P := prog) TB20_a TB20_w TB20_c := by constructor <;> decide
theorem TB20_tl : ∀ z, isN z = true → TailSpec (P := prog) TB20_c TB20_v TB20_e TB21_a z sD0 := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem TB21_sc : ScanSpec (P := prog) TB21_a TB21_w TB21_c := by constructor <;> decide
theorem TB21_tl : ∀ z, isN z = true → TailSpec (P := prog) TB21_c TB21_v TB21_e TB22_a z sD0 := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem TB22_sc : ScanSpec (P := prog) TB22_a TB22_w TB22_c := by constructor <;> decide
theorem TB22_tl : ∀ z, isN z = true → TailSpec (P := prog) TB22_c TB22_v TB22_e TB23_a z sD0 := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide
theorem TB23_sc : ScanSpec (P := prog) TB23_a TB23_w TB23_c := by constructor <;> decide
theorem TB23_tl : ∀ z, isN z = true → TailSpec (P := prog) TB23_c TB23_v TB23_e TBy z sB := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide

def seqQT (n : Nat) (L0 : List Sym) : List Sym := sH :: (List.replicate (1 - 1) sH ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sH :: (List.replicate (1 - 1) sH ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sH :: (List.replicate (1 - 1) sH ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ L0))))))))))))
def seqQE (E : List Sym) (n : Nat) : List Sym := ((((((((((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm) ++ List.replicate n sEm) ++ List.replicate n sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm) ++ List.replicate n sEm) ++ List.replicate n sEm)
theorem seqQE_eq (E : List Sym) (n : Nat) : seqQE E n = E ++ List.replicate (7 * n + 5) sEm := by
  simp only [seqQE, rep_app_assoc]
  exact rep_eq_count E _ _ sEm (by omega)
theorem seqQT_head (n : Nat) (hn : 1 ≤ n) (L0 : List Sym) : ∃ t, seqQT n L0 = sH :: t := ⟨_, rfl⟩
theorem seqQ (E : List Sym) (n : Nat) (hn : 1 ≤ n) (r0 : Sym) (rest : List Sym) (hr0 : isO r0 = true)
    (c0 : LConf p) (hc : atN Q0_a (seqQE E n) (List.replicate n sD1) (r0 :: rest) c0) :
    ∃ c', atN TBx E (List.replicate n sD1) (seqQT n (r0 :: rest)) c' ∧ LReach prog c0 c' := by
  unfold seqQT; unfold seqQE at hc
  obtain ⟨c1, h1, r1⟩ := ntimes' Q0_ma Q0_im (((((((((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm) ++ List.replicate n sEm) ++ List.replicate n sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm) ++ List.replicate n sEm) n hn r0 rest hr0 rfl c0 hc
  obtain ⟨c2, h2, r2⟩ := ntimes' Q1_ma Q1_im ((((((((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm) ++ List.replicate n sEm) ++ List.replicate n sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm) n hn sD0 (List.replicate (n - 1) sD0 ++ r0 :: rest) rfl rfl c1 h1
  obtain ⟨c3, h3, r3⟩ := ntimes' Q2_ma Q2_im (((((((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm) ++ List.replicate n sEm) ++ List.replicate n sEm) ++ List.replicate 1 sEm) n hn sD0 (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest)) rfl rfl c2 h2
  obtain ⟨c4, h4, r4⟩ := ins1' (X := sH) Q3_sc Q3_tl ((((((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm) ++ List.replicate n sEm) ++ List.replicate n sEm) n hn sD0 (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest))) rfl c3 h3
  obtain ⟨c5, h5, r5⟩ := ntimes' Q4_ma Q4_im (((((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm) ++ List.replicate n sEm) n hn sH (List.replicate (1 - 1) sH ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest)))) rfl rfl c4 h4
  obtain ⟨c6, h6, r6⟩ := ntimes' Q5_ma Q5_im ((((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm) n hn sD0 (List.replicate (n - 1) sD0 ++ sH :: (List.replicate (1 - 1) sH ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest))))) rfl rfl c5 h5
  obtain ⟨c7, h7, r7⟩ := ntimes' Q6_ma Q6_im (((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm) ++ List.replicate 1 sEm) n hn sD0 (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sH :: (List.replicate (1 - 1) sH ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest)))))) rfl rfl c6 h6
  obtain ⟨c8, h8, r8⟩ := ins1' (X := sH) Q7_sc Q7_tl ((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm) n hn sD0 (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sH :: (List.replicate (1 - 1) sH ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest))))))) rfl c7 h7
  obtain ⟨c9, h9, r9⟩ := ntimes' Q8_ma Q8_im (((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) n hn sH (List.replicate (1 - 1) sH ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sH :: (List.replicate (1 - 1) sH ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest)))))))) rfl rfl c8 h8
  obtain ⟨c10, h10, r10⟩ := ins1' (X := sD0) Q9_sc Q9_tl ((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) n hn sD0 (List.replicate (n - 1) sD0 ++ sH :: (List.replicate (1 - 1) sH ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sH :: (List.replicate (1 - 1) sH ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest))))))))) rfl c9 h9
  obtain ⟨c11, h11, r11⟩ := ins1' (X := sD0) Q10_sc Q10_tl (E ++ List.replicate 1 sEm) n hn sD0 (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sH :: (List.replicate (1 - 1) sH ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sH :: (List.replicate (1 - 1) sH ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest)))))))))) rfl c10 h10
  obtain ⟨c12, h12, r12⟩ := ins1' (X := sH) Q11_sc Q11_tl E n hn sD0 (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sH :: (List.replicate (1 - 1) sH ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sH :: (List.replicate (1 - 1) sH ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest))))))))))) rfl c11 h11
  exact ⟨c12, h12, r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans (r7.trans (r8.trans (r9.trans (r10.trans (r11.trans (r12)))))))))))⟩
theorem seqQ' (E : List Sym) (n : Nat) (hn : 1 ≤ n) (r0 : Sym) (rest : List Sym) (hr0 : isO r0 = true)
    (c0 : LConf p) (hc : atN Q0_a (E ++ List.replicate (7 * n + 5) sEm) (List.replicate n sD1) (r0 :: rest) c0) :
    ∃ c', atN TBx E (List.replicate n sD1) (seqQT n (r0 :: rest)) c' ∧ LReach prog c0 c' :=
  seqQ E n hn r0 rest hr0 c0 (by rw [seqQE_eq]; exact hc)

def seqTB0T (n : Nat) (L0 : List Sym) : List Sym := sB :: (List.replicate (1 - 1) sB ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ L0))))))
def seqTB0E (E : List Sym) (n : Nat) : List Sym := ((((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm)
theorem seqTB0E_eq (E : List Sym) (n : Nat) : seqTB0E E n = E ++ List.replicate (1 * n + 5) sEm := by
  simp only [seqTB0E, rep_app_assoc]
  exact rep_eq_count E _ _ sEm (by omega)
theorem seqTB0T_head (n : Nat) (hn : 1 ≤ n) (L0 : List Sym) : ∃ t, seqTB0T n L0 = sB :: t := ⟨_, rfl⟩
theorem seqTB0 (E : List Sym) (n : Nat) (hn : 1 ≤ n) (r0 : Sym) (rest : List Sym) (hr0 : isO r0 = true)
    (c0 : LConf p) (hc : atN TB0_a (seqTB0E E n) (List.replicate n sD1) (r0 :: rest) c0) :
    ∃ c', atN TB6_a E (List.replicate n sD1) (seqTB0T n (r0 :: rest)) c' ∧ LReach prog c0 c' := by
  unfold seqTB0T; unfold seqTB0E at hc
  obtain ⟨c1, h1, r1⟩ := ntimes' TB0_ma TB0_im (((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) n hn r0 rest hr0 rfl c0 hc
  obtain ⟨c2, h2, r2⟩ := ins1' (X := sD0) TB1_sc TB1_tl ((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) n hn sD0 (List.replicate (n - 1) sD0 ++ r0 :: rest) rfl c1 h1
  obtain ⟨c3, h3, r3⟩ := ins1' (X := sD0) TB2_sc TB2_tl (((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) n hn sD0 (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest)) rfl c2 h2
  obtain ⟨c4, h4, r4⟩ := ins1' (X := sD0) TB3_sc TB3_tl ((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) n hn sD0 (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest))) rfl c3 h3
  obtain ⟨c5, h5, r5⟩ := ins1' (X := sD0) TB4_sc TB4_tl (E ++ List.replicate 1 sEm) n hn sD0 (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest)))) rfl c4 h4
  obtain ⟨c6, h6, r6⟩ := ins1' (X := sB) TB5_sc TB5_tl E n hn sD0 (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest))))) rfl c5 h5
  exact ⟨c6, h6, r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6)))))⟩
theorem seqTB0' (E : List Sym) (n : Nat) (hn : 1 ≤ n) (r0 : Sym) (rest : List Sym) (hr0 : isO r0 = true)
    (c0 : LConf p) (hc : atN TB0_a (E ++ List.replicate (1 * n + 5) sEm) (List.replicate n sD1) (r0 :: rest) c0) :
    ∃ c', atN TB6_a E (List.replicate n sD1) (seqTB0T n (r0 :: rest)) c' ∧ LReach prog c0 c' :=
  seqTB0 E n hn r0 rest hr0 c0 (by rw [seqTB0E_eq]; exact hc)

def seqTB1T (n : Nat) (L0 : List Sym) : List Sym := sB :: (List.replicate (1 - 1) sB ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ L0))))))
def seqTB1E (E : List Sym) (n : Nat) : List Sym := ((((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm)
theorem seqTB1E_eq (E : List Sym) (n : Nat) : seqTB1E E n = E ++ List.replicate (1 * n + 5) sEm := by
  simp only [seqTB1E, rep_app_assoc]
  exact rep_eq_count E _ _ sEm (by omega)
theorem seqTB1T_head (n : Nat) (hn : 1 ≤ n) (L0 : List Sym) : ∃ t, seqTB1T n L0 = sB :: t := ⟨_, rfl⟩
theorem seqTB1 (E : List Sym) (n : Nat) (hn : 1 ≤ n) (r0 : Sym) (rest : List Sym) (hr0 : isO r0 = true)
    (c0 : LConf p) (hc : atN TB6_a (seqTB1E E n) (List.replicate n sD1) (r0 :: rest) c0) :
    ∃ c', atN TB12_a E (List.replicate n sD1) (seqTB1T n (r0 :: rest)) c' ∧ LReach prog c0 c' := by
  unfold seqTB1T; unfold seqTB1E at hc
  obtain ⟨c1, h1, r1⟩ := ntimes' TB6_ma TB6_im (((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) n hn r0 rest hr0 rfl c0 hc
  obtain ⟨c2, h2, r2⟩ := ins1' (X := sD0) TB7_sc TB7_tl ((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) n hn sD0 (List.replicate (n - 1) sD0 ++ r0 :: rest) rfl c1 h1
  obtain ⟨c3, h3, r3⟩ := ins1' (X := sD0) TB8_sc TB8_tl (((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) n hn sD0 (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest)) rfl c2 h2
  obtain ⟨c4, h4, r4⟩ := ins1' (X := sD0) TB9_sc TB9_tl ((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) n hn sD0 (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest))) rfl c3 h3
  obtain ⟨c5, h5, r5⟩ := ins1' (X := sD0) TB10_sc TB10_tl (E ++ List.replicate 1 sEm) n hn sD0 (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest)))) rfl c4 h4
  obtain ⟨c6, h6, r6⟩ := ins1' (X := sB) TB11_sc TB11_tl E n hn sD0 (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest))))) rfl c5 h5
  exact ⟨c6, h6, r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6)))))⟩
theorem seqTB1' (E : List Sym) (n : Nat) (hn : 1 ≤ n) (r0 : Sym) (rest : List Sym) (hr0 : isO r0 = true)
    (c0 : LConf p) (hc : atN TB6_a (E ++ List.replicate (1 * n + 5) sEm) (List.replicate n sD1) (r0 :: rest) c0) :
    ∃ c', atN TB12_a E (List.replicate n sD1) (seqTB1T n (r0 :: rest)) c' ∧ LReach prog c0 c' :=
  seqTB1 E n hn r0 rest hr0 c0 (by rw [seqTB1E_eq]; exact hc)

def seqTB2T (n : Nat) (L0 : List Sym) : List Sym := sB :: (List.replicate (1 - 1) sB ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ L0))))))
def seqTB2E (E : List Sym) (n : Nat) : List Sym := ((((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm)
theorem seqTB2E_eq (E : List Sym) (n : Nat) : seqTB2E E n = E ++ List.replicate (1 * n + 5) sEm := by
  simp only [seqTB2E, rep_app_assoc]
  exact rep_eq_count E _ _ sEm (by omega)
theorem seqTB2T_head (n : Nat) (hn : 1 ≤ n) (L0 : List Sym) : ∃ t, seqTB2T n L0 = sB :: t := ⟨_, rfl⟩
theorem seqTB2 (E : List Sym) (n : Nat) (hn : 1 ≤ n) (r0 : Sym) (rest : List Sym) (hr0 : isO r0 = true)
    (c0 : LConf p) (hc : atN TB12_a (seqTB2E E n) (List.replicate n sD1) (r0 :: rest) c0) :
    ∃ c', atN TB18_a E (List.replicate n sD1) (seqTB2T n (r0 :: rest)) c' ∧ LReach prog c0 c' := by
  unfold seqTB2T; unfold seqTB2E at hc
  obtain ⟨c1, h1, r1⟩ := ntimes' TB12_ma TB12_im (((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) n hn r0 rest hr0 rfl c0 hc
  obtain ⟨c2, h2, r2⟩ := ins1' (X := sD0) TB13_sc TB13_tl ((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) n hn sD0 (List.replicate (n - 1) sD0 ++ r0 :: rest) rfl c1 h1
  obtain ⟨c3, h3, r3⟩ := ins1' (X := sD0) TB14_sc TB14_tl (((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) n hn sD0 (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest)) rfl c2 h2
  obtain ⟨c4, h4, r4⟩ := ins1' (X := sD0) TB15_sc TB15_tl ((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) n hn sD0 (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest))) rfl c3 h3
  obtain ⟨c5, h5, r5⟩ := ins1' (X := sD0) TB16_sc TB16_tl (E ++ List.replicate 1 sEm) n hn sD0 (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest)))) rfl c4 h4
  obtain ⟨c6, h6, r6⟩ := ins1' (X := sB) TB17_sc TB17_tl E n hn sD0 (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest))))) rfl c5 h5
  exact ⟨c6, h6, r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6)))))⟩
theorem seqTB2' (E : List Sym) (n : Nat) (hn : 1 ≤ n) (r0 : Sym) (rest : List Sym) (hr0 : isO r0 = true)
    (c0 : LConf p) (hc : atN TB12_a (E ++ List.replicate (1 * n + 5) sEm) (List.replicate n sD1) (r0 :: rest) c0) :
    ∃ c', atN TB18_a E (List.replicate n sD1) (seqTB2T n (r0 :: rest)) c' ∧ LReach prog c0 c' :=
  seqTB2 E n hn r0 rest hr0 c0 (by rw [seqTB2E_eq]; exact hc)

def seqTB3T (n : Nat) (L0 : List Sym) : List Sym := sB :: (List.replicate (1 - 1) sB ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ L0))))))
def seqTB3E (E : List Sym) (n : Nat) : List Sym := ((((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate n sEm)
theorem seqTB3E_eq (E : List Sym) (n : Nat) : seqTB3E E n = E ++ List.replicate (1 * n + 5) sEm := by
  simp only [seqTB3E, rep_app_assoc]
  exact rep_eq_count E _ _ sEm (by omega)
theorem seqTB3T_head (n : Nat) (hn : 1 ≤ n) (L0 : List Sym) : ∃ t, seqTB3T n L0 = sB :: t := ⟨_, rfl⟩
theorem seqTB3 (E : List Sym) (n : Nat) (hn : 1 ≤ n) (r0 : Sym) (rest : List Sym) (hr0 : isO r0 = true)
    (c0 : LConf p) (hc : atN TB18_a (seqTB3E E n) (List.replicate n sD1) (r0 :: rest) c0) :
    ∃ c', atN TBy E (List.replicate n sD1) (seqTB3T n (r0 :: rest)) c' ∧ LReach prog c0 c' := by
  unfold seqTB3T; unfold seqTB3E at hc
  obtain ⟨c1, h1, r1⟩ := ntimes' TB18_ma TB18_im (((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) n hn r0 rest hr0 rfl c0 hc
  obtain ⟨c2, h2, r2⟩ := ins1' (X := sD0) TB19_sc TB19_tl ((((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) n hn sD0 (List.replicate (n - 1) sD0 ++ r0 :: rest) rfl c1 h1
  obtain ⟨c3, h3, r3⟩ := ins1' (X := sD0) TB20_sc TB20_tl (((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) n hn sD0 (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest)) rfl c2 h2
  obtain ⟨c4, h4, r4⟩ := ins1' (X := sD0) TB21_sc TB21_tl ((E ++ List.replicate 1 sEm) ++ List.replicate 1 sEm) n hn sD0 (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest))) rfl c3 h3
  obtain ⟨c5, h5, r5⟩ := ins1' (X := sD0) TB22_sc TB22_tl (E ++ List.replicate 1 sEm) n hn sD0 (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest)))) rfl c4 h4
  obtain ⟨c6, h6, r6⟩ := ins1' (X := sB) TB23_sc TB23_tl E n hn sD0 (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (1 - 1) sD0 ++ sD0 :: (List.replicate (n - 1) sD0 ++ r0 :: rest))))) rfl c5 h5
  exact ⟨c6, h6, r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6)))))⟩
theorem seqTB3' (E : List Sym) (n : Nat) (hn : 1 ≤ n) (r0 : Sym) (rest : List Sym) (hr0 : isO r0 = true)
    (c0 : LConf p) (hc : atN TB18_a (E ++ List.replicate (1 * n + 5) sEm) (List.replicate n sD1) (r0 :: rest) c0) :
    ∃ c', atN TBy E (List.replicate n sD1) (seqTB3T n (r0 :: rest)) c' ∧ LReach prog c0 c' :=
  seqTB3 E n hn r0 rest hr0 c0 (by rw [seqTB3E_eq]; exact hc)

def seqTBT (n : Nat) (L0 : List Sym) : List Sym := seqTB3T n (seqTB2T n (seqTB1T n (seqTB0T n L0)))
theorem seqTB (E : List Sym) (n : Nat) (hn : 1 ≤ n) (r0 : Sym) (rest : List Sym) (hr0 : isO r0 = true)
    (c0 : LConf p) (hc : atN TB0_a (E ++ List.replicate (4 * n + 20) sEm) (List.replicate n sD1) (r0 :: rest) c0) :
    ∃ c', atN TBy E (List.replicate n sD1) (seqTBT n (r0 :: rest)) c' ∧ LReach prog c0 c' := by
  have e : ∀ k, E ++ List.replicate (k * (n + 5) + (1 * n + 5)) sEm = (E ++ List.replicate (k * (n + 5)) sEm) ++ List.replicate (1 * n + 5) sEm :=
    fun k => by rw [rep_app_assoc]
  rw [show 4 * n + 20 = 3 * (n + 5) + (1 * n + 5) by omega, e] at hc
  obtain ⟨c1, h1, r1⟩ := seqTB0' _ n hn r0 rest hr0 c0 hc
  obtain ⟨t0, ht0⟩ := seqTB0T_head n hn (r0 :: rest)
  rw [show 3 * (n + 5) = 2 * (n + 5) + (1 * n + 5) by omega, e, ht0] at h1
  obtain ⟨c2, h2, r2⟩ := seqTB1' _ n hn _ _ rfl c1 h1
  obtain ⟨t1, ht1⟩ := seqTB1T_head n hn (sB :: t0)
  rw [show 2 * (n + 5) = 1 * (n + 5) + (1 * n + 5) by omega, e, ht1] at h2
  obtain ⟨c3, h3, r3⟩ := seqTB2' _ n hn _ _ rfl c2 h2
  obtain ⟨t2, ht2⟩ := seqTB2T_head n hn (sB :: t1)
  rw [show 1 * (n + 5) = 0 * (n + 5) + (1 * n + 5) by omega, e, ht2] at h3
  obtain ⟨c4, h4, r4⟩ := seqTB3' _ n hn _ _ rfl c3 h3
  refine ⟨c4, ?_, r1.trans (r2.trans (r3.trans r4))⟩
  simp only [Nat.zero_mul, List.replicate_zero, List.append_nil] at h4
  simpa [seqTBT, ht0, ht1, ht2] using h4

end DLBAParity.HwDec6.Loop
