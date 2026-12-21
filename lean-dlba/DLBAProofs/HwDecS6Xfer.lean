import DLBAProofs.HwDecS6Step1

/-!
# S6U simStep, part 5: generic phase lemmas of the state transfer (zig-zag).
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6

/-- Not `#` (and a used code). -/
def notH (x : Sym) : Bool := x.val != 12 && x.val != 10 && x.val != 11
def okP (x : Sym) : Bool := noP x && x.val != 10 && x.val != 11
def okS (x : Sym) : Bool := noS x && x.val != 10 && x.val != 11

theorem walkL_TR1 : ∀ x, notH x = true → prog.δL TR1 x = .go TR1 x .L := by decide
theorem walkL_ADV : ∀ x, notH x = true → prog.δL ADV x = .go ADV x .L := by decide
theorem walkL_Z0 : ∀ x, notH x = true → prog.δL Z0 x = .go Z0 x .L := by decide
theorem walkR_ADV2 : ∀ x, okP x = true → prog.δL ADV2 x = .go ADV2 x .R := by decide
theorem walkR_Z1 : ∀ x, okS x = true → prog.δL Z1 x = .go Z1 x .R := by decide

/-- One step left (writing `z'`), then walk left over `Y` to `#`, then one step right. -/
theorem toH (ℓ : Sym) (n : Nat) {s s' s'' : Fin p} {z z' : Sym}
    (h1 : prog.δL s z = .go s' z' .L) (hw : ∀ x, notH x = true → prog.δL s' x = .go s' x .L)
    (hH : prog.δL s' sH = .go s'' sH .R) (Y rs : List Sym) (hY : ∀ y ∈ Y, notH y = true) :
    LReach prog ⟨s, hd ℓ n ++ Y, z :: rs⟩ ⟨s'', hd ℓ n, Y ++ z' :: rs⟩ := by
  have ehd : hd ℓ n = (ℓ :: List.replicate n sD1) ++ [sH] := by simp [hd]
  rcases List.eq_nil_or_concat Y with hY0 | ⟨Y', y, rfl⟩
  · subst hY0
    have a1 := lstepL (P := prog) (ls := ℓ :: List.replicate n sD1) (x := sH) (rs := rs) h1
    have a2 := lstepR (P := prog) (ls := ℓ :: List.replicate n sD1) (rs := z' :: rs) hH
    rw [ehd]
    have := LReach.step_trans a1 (LReach.of_step a2)
    simpa using this
  · have a1 := lstepL (P := prog) (ls := hd ℓ n ++ Y') (x := y) (rs := rs) h1
    have a2 := walkLb hw (ℓ :: List.replicate n sD1) Y' (z' :: rs) sH y (by
      intro w hw'; simp only [List.mem_cons] at hw'
      rcases hw' with h | h
      · subst h; exact hY _ (by simp)
      · exact hY w (by simp [h]))
    have a3 := lstepR (P := prog) (ls := ℓ :: List.replicate n sD1) (rs := Y' ++ y :: z' :: rs) hH
    rw [ehd] at a1 ⊢
    have := LReach.step_trans (by simpa using a1) (a2.trans (LReach.of_step (by simpa using a3)))
    simpa using this

/-- `ADV2`: walk right to the ptr bar, unmark it, enter the skip. -/
theorem adv2_walk (ls T1 rs : List Sym) (sr : Bool) (h1 : ∀ x ∈ T1, okP x = true) :
    LReach prog ⟨ADV2, ls, T1 ++ barS true sr :: rs⟩ ⟨SB3, ls ++ T1 ++ [barS false sr], rs⟩ := by
  have a1 := walkRb walkR_ADV2 T1 ls (barS true sr :: rs) h1
  have hb : prog.δL ADV2 (barS true sr) = .go SB3 (barS false sr) .R := by cases sr <;> decide
  exact a1.trans (LReach.of_step (lstepR hb))

/-- `Z1`: walk right to the src bar, step onto the entry's fields. -/
theorem z1_walk (ls T1 rs : List Sym) (pt : Bool) (h1 : ∀ x ∈ T1, okS x = true) :
    LReach prog ⟨Z1, ls, T1 ++ barS pt true :: rs⟩ ⟨Z2a, ls ++ T1 ++ [barS pt true], rs⟩ := by
  have a1 := walkRb walkR_Z1 T1 ls (barS pt true :: rs) h1
  have hb : prog.δL Z1 (barS pt true) = .go Z2a (barS pt true) .R := by cases pt <;> decide
  exact a1.trans (LReach.of_step (lstepR hb))

/-- The four field digits of the src entry. -/
theorem z2_fields (ls rs : List Sym) (a b c d : Fin 2) :
    LReach prog ⟨Z2a, ls, dg a :: dg b :: dg c :: dg d :: rs⟩ ⟨Z3, ls ++ [dg a, dg b, dg c, dg d], rs⟩ := by
  have f1 : ∀ x : Fin 2, prog.δL Z2a (dg x) = .go Z2b (dg x) .R := by decide
  have f2 : ∀ x : Fin 2, prog.δL Z2b (dg x) = .go Z2c (dg x) .R := by decide
  have f3 : ∀ x : Fin 2, prog.δL Z2c (dg x) = .go Z2d (dg x) .R := by decide
  have f4 : ∀ x : Fin 2, prog.δL Z2d (dg x) = .go Z3 (dg x) .R := by decide
  have := LReach.step_trans (lstepR (ls := ls) (f1 a)) (LReach.step_trans (lstepR (f2 b))
    (LReach.step_trans (lstepR (f3 c)) (LReach.of_step (lstepR (rs := rs) (f4 d)))))
  simpa using this

/-- `Z3` over the `c` marks already set. -/
theorem z3_marks (ls rs : List Sym) (c : Nat) :
    LReach prog ⟨Z3, ls, List.replicate c sM0 ++ rs⟩ ⟨Z3, ls ++ List.replicate c sM0, rs⟩ := by
  have := walkRb (s := Z3) (g := fun x => x == sM0) (fun x hx => by
    simp at hx; subst hx; rfl) (List.replicate c sM0) ls rs (by intro y hy; simp [(List.mem_replicate.1 hy).2])
  exact this

/-- `SBk` over the digits of an entry (marks allowed). -/
theorem sb_digits (k : Fin p) (hk : k = SB3 ∨ k = SB2 ∨ k = SB1 ∨ k = SB0) {n : Nat} (e : Ent n)
    (c : Nat) (ls rs : List Sym) :
    LReach prog ⟨k, ls, edigM e c ++ rs⟩ ⟨k, ls ++ edigM e c, rs⟩ := by
  have hw : ∀ x : Sym, decide (x.val < 4) = true → prog.δL k x = .go k x .R := by
    rcases hk with rfl | rfl | rfl | rfl <;> decide
  refine walkRb (g := fun x => decide (x.val < 4)) hw _ ls rs ?_
  intro x hx
  rcases edigM_mem e c x hx with h | ⟨b, h⟩ <;> subst h
  · rfl
  · rcases fin2 b with rfl | rfl <;> rfl

end DLBAParity.HwDec6.Loop

/-!
# S6U simStep, part 6: the zig-zag loop of the state transfer.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6

theorem tblA_congr {n : Nat} : ∀ (es : List (Ent n)) (k P S c P' S' c' : Nat),
    (∀ j, k ≤ j → j < k + es.length → (j == P) = (j == P') ∧ (j == S) = (j == S') ∧
      (j = S → c = c')) →
    tblA es k P S c = tblA es k P' S' c'
  | [], _, _, _, _, _, _, _, _ => rfl
  | e :: es, k, P, S, c, P', S', c', h => by
    obtain ⟨h1, h2, h3⟩ := h k (Nat.le_refl _) (by simp)
    have ih := tblA_congr es (k + 1) P S c P' S' c' (fun j hj1 hj2 => h j (by omega) (by simp; omega))
    simp only [tblA, h1, h2, ih]
    congr 2
    by_cases hk : k = S
    · have : k = S' := by
        have := h2; simp [hk] at this; omega
      simp only [hk, ← this, if_true, h3 hk]
    · have : k ≠ S' := by
        intro h'; have := h2; simp [h', hk] at this; omega
      simp [hk, this]

/-- The rest of a one-hot field after position `c`. -/
def ohr (n q c : Nat) : List Sym := List.replicate (q - c - 1) sD0 ++ sD1 :: List.replicate (n - 1 - q) sD0

theorem ohm_lt (n q c : Nat) (h : c < q) : ohm n q c = List.replicate c sM0 ++ sD0 :: ohr n q c := by
  have : q - c = (q - c - 1) + 1 := by omega
  unfold ohm ohr
  rw [this, List.replicate_succ]
  simp only [List.append_assoc, List.cons_append, Nat.add_sub_cancel]

theorem ohm_lt' (n q c : Nat) (h : c < q) :
    ohm n q (c + 1) = List.replicate c sM0 ++ sM0 :: ohr n q c := by
  have : q - (c + 1) = q - c - 1 := by omega
  unfold ohm ohr
  rw [this, List.replicate_succ']
  simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem ohm_eq (n q : Nat) : ohm n q q = List.replicate q sM0 ++ sD1 :: List.replicate (n - 1 - q) sD0 := by
  simp [ohm]

/-- The SB skip over the rest of the old ptr block (three plain/src bars). -/
theorem sb_skip {n : Nat} (eP e1 e2 e3 : Ent n) (cP c1 c2 c3 : Nat) (s1 s2 s3 : Bool)
    (ls rs : List Sym) :
    LReach prog ⟨SB3, ls, edigM eP cP ++ entM (barS false s1) e1 c1 ++ entM (barS false s2) e2 c2 ++
        entM (barS false s3) e3 c3 ++ rs⟩
      ⟨SB0, ls ++ edigM eP cP ++ entM (barS false s1) e1 c1 ++ entM (barS false s2) e2 c2 ++
        entM (barS false s3) e3 c3, rs⟩ := by
  have b3 : ∀ s : Bool, prog.δL SB3 (barS false s) = .go SB2 (barS false s) .R := by decide
  have b2 : ∀ s : Bool, prog.δL SB2 (barS false s) = .go SB1 (barS false s) .R := by decide
  have b1 : ∀ s : Bool, prog.δL SB1 (barS false s) = .go SB0 (barS false s) .R := by decide
  have a1 := sb_digits SB3 (by simp) eP cP ls (barS false s1 :: edigM e1 c1 ++ entM (barS false s2) e2 c2 ++
        entM (barS false s3) e3 c3 ++ rs)
  have a2 := lstepR (P := prog) (ls := ls ++ edigM eP cP) (rs := edigM e1 c1 ++ entM (barS false s2) e2 c2 ++
        entM (barS false s3) e3 c3 ++ rs) (b3 s1)
  have a3 := sb_digits SB2 (by simp) e1 c1 (ls ++ edigM eP cP ++ [barS false s1])
    (barS false s2 :: edigM e2 c2 ++ entM (barS false s3) e3 c3 ++ rs)
  have a4 := lstepR (P := prog) (ls := ls ++ edigM eP cP ++ [barS false s1] ++ edigM e1 c1)
    (rs := edigM e2 c2 ++ entM (barS false s3) e3 c3 ++ rs) (b2 s2)
  have a5 := sb_digits SB1 (by simp) e2 c2 (ls ++ edigM eP cP ++ [barS false s1] ++ edigM e1 c1 ++ [barS false s2])
    (barS false s3 :: edigM e3 c3 ++ rs)
  have a6 := lstepR (P := prog)
    (ls := ls ++ edigM eP cP ++ [barS false s1] ++ edigM e1 c1 ++ [barS false s2] ++ edigM e2 c2)
    (rs := edigM e3 c3 ++ rs) (b1 s3)
  have a7 := sb_digits SB0 (by simp) e3 c3
    (ls ++ edigM eP cP ++ [barS false s1] ++ edigM e1 c1 ++ [barS false s2] ++ edigM e2 c2 ++ [barS false s3]) rs
  have := (by simpa [entM] using a1 : LReach prog _ _).trans (LReach.step_trans (by simpa [entM] using a2)
    ((by simpa [entM] using a3 : LReach prog _ _).trans (LReach.step_trans (by simpa [entM] using a4)
    ((by simpa [entM] using a5 : LReach prog _ _).trans (LReach.step_trans (by simpa [entM] using a6)
    (by simpa [entM] using a7))))))
  simpa [entM] using this

end DLBAParity.HwDec6.Loop

/-!
# S6U simStep, part 7: one round of the zig-zag (the candidate block advances by one).
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6

/-- Five consecutive entries starting at `k` (for the SB skip). -/
theorem tblA_window {n : Nat} (es : List (Ent n)) (k X S c : Nat) (hk : k + 5 ≤ es.length) :
    tblA es 0 X S c = tblA (es.take k) 0 X S c ++
      (entM (barS (k == X) (k == S)) (es[k]'(by omega)) (if k = S then c else 0) ++
       entM (barS (k + 1 == X) (k + 1 == S)) (es[k + 1]'(by omega)) (if k + 1 = S then c else 0) ++
       entM (barS (k + 2 == X) (k + 2 == S)) (es[k + 2]'(by omega)) (if k + 2 = S then c else 0) ++
       entM (barS (k + 3 == X) (k + 3 == S)) (es[k + 3]'(by omega)) (if k + 3 = S then c else 0) ++
       entM (barS (k + 4 == X) (k + 4 == S)) (es[k + 4]'(by omega)) (if k + 4 = S then c else 0)) ++
      tblA (es.drop (k + 5)) (k + 5) X S c := by
  have d0 : es.drop k = es[k]'(by omega) :: es.drop (k + 1) := List.drop_eq_getElem_cons _
  have d1 : es.drop (k + 1) = es[k + 1]'(by omega) :: es.drop (k + 2) := List.drop_eq_getElem_cons _
  have d2 : es.drop (k + 2) = es[k + 2]'(by omega) :: es.drop (k + 3) := List.drop_eq_getElem_cons _
  have d3 : es.drop (k + 3) = es[k + 3]'(by omega) :: es.drop (k + 4) := List.drop_eq_getElem_cons _
  have d4 : es.drop (k + 4) = es[k + 4]'(by omega) :: es.drop (k + 5) := List.drop_eq_getElem_cons _
  have e0 : tblA es 0 X S c = tblA (es.take k) 0 X S c ++ tblA (es.drop k) k X S c := by
    conv => lhs; rw [← List.take_append_drop k es]
    rw [tblA_append]
    simp [Nat.min_eq_left (by omega : k ≤ es.length)]
  rw [e0, d0, d1, d2, d3, d4]
  simp only [tblA, List.append_assoc]

theorem LReach.cast {s s' : Fin p} {ls rs ls' rs' L1 R1 L2 R2 : List Sym}
    (h : LReach prog ⟨s, ls, rs⟩ ⟨s', ls', rs'⟩) (e1 : ls = L1) (e2 : rs = R1) (e3 : ls' = L2)
    (e4 : rs' = R2) : LReach prog ⟨s, L1, R1⟩ ⟨s', L2, R2⟩ := by
  subst e1 e2 e3 e4; exact h

theorem tblA_congr' {n : Nat} (es : List (Ent n)) (k P S c P' c' : Nat)
    (hP : ∀ j, k ≤ j → j < k + es.length → (j = P ↔ j = P'))
    (hc : S < k ∨ k + es.length ≤ S ∨ c = c') : tblA es k P S c = tblA es k P' S c' := by
  apply tblA_congr
  intro j h1 h2
  refine ⟨?_, rfl, ?_⟩
  · have := hP j h1 h2
    by_cases h : j = P
    · have h' : j = P' := this.1 h
      rw [show (j == P) = true from beq_iff_eq.2 h, show (j == P') = true from beq_iff_eq.2 h']
    · have h' : j ≠ P' := fun e => h (this.2 e)
      rw [show (j == P) = false from beq_eq_false_iff_ne.2 h,
        show (j == P') = false from beq_eq_false_iff_ne.2 h']
  · intro hj; rcases hc with hc | hc | hc
    · omega
    · omega
    · exact hc

theorem notH_tbl {n : Nat} (es : List (Ent n)) (k P S c : Nat) :
    ∀ x ∈ tblA es k P S c, notH x = true :=
  tblA_pred P S c notH es k rfl (by decide) (fun j _ _ => by
    cases (j == P) <;> cases (j == S) <;> decide)

theorem okP_tbl {n : Nat} (es : List (Ent n)) (k P S c : Nat) (h : P < k ∨ k + es.length ≤ P) :
    ∀ x ∈ tblA es k P S c, okP x = true :=
  tblA_pred P S c okP es k rfl (by decide) (fun j h1 h2 => by
    have : (j == P) = false := by simp; omega
    rw [this]; cases (j == S) <;> decide)

theorem okS_tbl {n : Nat} (es : List (Ent n)) (k P S c : Nat) (h : S < k ∨ k + es.length ≤ S) :
    ∀ x ∈ tblA es k P S c, okS x = true :=
  tblA_pred P S c okS es k rfl (by decide) (fun j h1 h2 => by
    have : (j == S) = false := by simp; omega
    rw [this]; cases (j == P) <;> decide)

/-- The loop invariant of the transfer: head on the `d` field of the src entry, ptr on block `c`,
`c` marks in the src one-hot field. -/
def zinv {n : Nat} (ℓ : Sym) (es : List (Ent n)) (S : Nat) (hS : S < es.length) (c : Nat)
    (R : List Sym) : LConf p :=
  ⟨Z2a, hd ℓ n ++ tblA (es.take S) 0 (4 * c) S c ++ [barS (S == 4 * c) true],
    edigM (es[S]'hS) c ++ tblA (es.drop (S + 1)) (S + 1) (4 * c) S c ++ sH :: R⟩

theorem dg_notH : ∀ b : Fin 2, notH (dg b) = true := by decide
theorem bar_notH : ∀ a b : Bool, notH (barS a b) = true := by decide

/-- Phase A of a round: skip the fields, mark the next one-hot digit, go back to `#`. -/
theorem zig_A {n : Nat} (ℓ : Sym) (es : List (Ent n)) (S : Nat) (hS : S < es.length) (c : Nat)
    (hc : c < (es[S]'hS).q.val) (R : List Sym) :
    LReach prog (zinv ℓ es S hS c R)
      ⟨ADV2, hd ℓ n, tblA es 0 (4 * c) S (c + 1) ++ sH :: R⟩ := by
  -- the target tape, split at the src entry
  have hsplit := tblA_split (4 * c) S (c + 1) es S hS
  have hpre := tblA_congr' (es.take S) 0 (4 * c) S (c + 1) (4 * c) c (fun _ _ _ => Iff.rfl)
    (Or.inr (Or.inl (by simp; omega)))
  have hpost := tblA_congr' (es.drop (S + 1)) (S + 1) (4 * c) S (c + 1) (4 * c) c (fun _ _ _ => Iff.rfl)
    (Or.inl (by omega))
  simp only [beq_self_eq_true, if_true] at hsplit
  rw [hsplit, hpre, hpost]
  unfold zinv
  generalize es[S]'hS = eS at hc ⊢
  generalize tblA (es.take S) 0 (4 * c) S c = X at *
  generalize tblA (es.drop (S + 1)) (S + 1) (4 * c) S c = Tq
  have hA1 := z2_fields (hd ℓ n ++ X ++ [barS (S == 4 * c) true]) (ohm n eS.q.val c ++ Tq ++ sH :: R)
    eS.d eS.s1 eS.s2 eS.dir
  have hA2 := z3_marks (hd ℓ n ++ X ++ [barS (S == 4 * c) true] ++ [dg eS.d, dg eS.s1, dg eS.s2, dg eS.dir])
    (sD0 :: ohr n eS.q.val c ++ Tq ++ sH :: R) c
  have hY : ∀ y ∈ X ++ [barS (S == 4 * c) true] ++ [dg eS.d, dg eS.s1, dg eS.s2, dg eS.dir] ++
      List.replicate c sM0, notH y = true := by
    intro y hy
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hy
    rcases hy with (((h | h) | (h | h | h | h)) | ⟨_, h⟩)
    · rw [← hpre] at h; exact notH_tbl _ _ _ _ _ y h
    · subst h; exact bar_notH _ _
    all_goals (subst h; first | exact dg_notH _ | rfl)
  have hA3 := toH ℓ n (s := Z3) (s' := ADV) (s'' := ADV2) (z := sD0) (z' := sM0) (by decide)
    walkL_ADV (by decide) _ (ohr n eS.q.val c ++ Tq ++ sH :: R) hY
  have e2 : edigM eS c ++ Tq ++ sH :: R =
      dg eS.d :: dg eS.s1 :: dg eS.s2 :: dg eS.dir :: (ohm n eS.q.val c ++ Tq ++ sH :: R) := by
    simp [edigM]
  have e4 : ohm n eS.q.val c ++ Tq ++ sH :: R =
      List.replicate c sM0 ++ (sD0 :: ohr n eS.q.val c ++ Tq ++ sH :: R) := by
    rw [ohm_lt n eS.q.val c hc]; simp
  rw [e2]
  refine (LReach.cast hA1 rfl rfl rfl e4).trans (hA2.trans (LReach.cast hA3 (by simp) (by simp) rfl ?_))
  simp [entM, edigM, ohm_lt' n eS.q.val c hc]

theorem tblA_take_succ {n : Nat} (es : List (Ent n)) (k X S c : Nat) (hk : k < es.length) :
    tblA (es.take (k + 1)) 0 X S c = tblA (es.take k) 0 X S c ++
      entM (barS (k == X) (k == S)) (es[k]'hk) (if k = S then c else 0) := by
  rw [List.take_add_one, tblA_append]
  simp [List.getElem?_eq_getElem hk, tblA, Nat.min_eq_left (Nat.le_of_lt hk)]

theorem tblA_drop {n : Nat} (es : List (Ent n)) (k X S c : Nat) (hk : k < es.length) :
    tblA (es.drop k) k X S c = entM (barS (k == X) (k == S)) (es[k]'hk) (if k = S then c else 0) ++
      tblA (es.drop (k + 1)) (k + 1) X S c := by
  rw [List.drop_eq_getElem_cons hk]; rfl

/-- Phase B of a round: move the ptr from block `c` to block `c + 1`, return to the src entry. -/
theorem zig_B {n : Nat} (ℓ : Sym) (es : List (Ent n)) (S : Nat) (hS : S < es.length) (c : Nat)
    (hk : 4 * c + 5 ≤ es.length) (R : List Sym) :
    LReach prog ⟨ADV2, hd ℓ n, tblA es 0 (4 * c) S (c + 1) ++ sH :: R⟩ (zinv ℓ es S hS (c + 1) R) := by
  have hc4 : 4 * (c + 1) = 4 * c + 4 := by omega
  unfold zinv; rw [hc4]
  -- the pieces of the window at the old ptr block
  have tk : (es.take (4 * c)).length = 4 * c := by simp; omega
  have T1ok := okP_tbl (es.take (4 * c)) 0 (4 * c) S (c + 1) (Or.inr (by omega))
  have hw := tblA_window es (4 * c) (4 * c) S (c + 1) hk
  have f1 : (4 * c + 1 == 4 * c) = false := by simp
  have f2 : (4 * c + 2 == 4 * c) = false := by simp
  have f3 : (4 * c + 3 == 4 * c) = false := by simp
  have f4 : (4 * c + 4 == 4 * c) = false := by simp
  simp only [beq_self_eq_true, f1, f2, f3, f4] at hw
  rw [hw]
  generalize hT1 : tblA (es.take (4 * c)) 0 (4 * c) S (c + 1) = T1 at T1ok
  generalize hTd : tblA (es.drop (4 * c + 5)) (4 * c + 5) (4 * c) S (c + 1) = Td
  -- ADV2 to the ptr bar, SB skip
  have a1 := adv2_walk (hd ℓ n) T1
    (edigM (es[4 * c]'(by omega)) (if 4 * c = S then c + 1 else 0) ++
      entM (barS false (4 * c + 1 == S)) (es[4 * c + 1]'(by omega)) (if 4 * c + 1 = S then c + 1 else 0) ++
      entM (barS false (4 * c + 2 == S)) (es[4 * c + 2]'(by omega)) (if 4 * c + 2 = S then c + 1 else 0) ++
      entM (barS false (4 * c + 3 == S)) (es[4 * c + 3]'(by omega)) (if 4 * c + 3 = S then c + 1 else 0) ++
      (barS false (4 * c + 4 == S) :: edigM (es[4 * c + 4]'(by omega)) (if 4 * c + 4 = S then c + 1 else 0)
        ++ Td ++ sH :: R)) (4 * c == S) T1ok
  have a2 := sb_skip (es[4 * c]'(by omega)) (es[4 * c + 1]'(by omega)) (es[4 * c + 2]'(by omega))
    (es[4 * c + 3]'(by omega)) (if 4 * c = S then c + 1 else 0) (if 4 * c + 1 = S then c + 1 else 0)
    (if 4 * c + 2 = S then c + 1 else 0) (if 4 * c + 3 = S then c + 1 else 0)
    (4 * c + 1 == S) (4 * c + 2 == S) (4 * c + 3 == S) (hd ℓ n ++ T1 ++ [barS false (4 * c == S)])
    (barS false (4 * c + 4 == S) :: edigM (es[4 * c + 4]'(by omega)) (if 4 * c + 4 = S then c + 1 else 0)
        ++ Td ++ sH :: R)
  refine LReach.cast (a1.trans ((LReach.cast a2 rfl (by simp [entM]) rfl rfl).trans ?_)) rfl
    (by simp [entM]) rfl rfl
  -- the new table (ptr on block c + 1), in window form
  have hT1' : tblA (es.take (4 * c)) 0 (4 * c + 4) S (c + 1) = T1 := by
    rw [← hT1]; apply tblA_congr'
    · intro j _ h2; rw [tk] at h2; omega
    · exact Or.inr (Or.inr rfl)
  have hTd' : tblA (es.drop (4 * c + 5)) (4 * c + 5) (4 * c + 4) S (c + 1) = Td := by
    rw [← hTd]; apply tblA_congr'
    · intro j h1 _; omega
    · exact Or.inr (Or.inr rfl)
  have g0 : (4 * c == 4 * c + 4) = false := by simp
  have g1 : (4 * c + 1 == 4 * c + 4) = false := by simp
  have g2 : (4 * c + 2 == 4 * c + 4) = false := by simp
  have g3 : (4 * c + 3 == 4 * c + 4) = false := by simp
  have hW := tblA_window es (4 * c) (4 * c + 4) S (c + 1) hk
  simp only [g0, g1, g2, g3, beq_self_eq_true, hT1', hTd'] at hW
  by_cases hSe : S = 4 * c + 4
  · -- the new ptr block holds src: SB0 marks it and steps onto the fields
    subst hSe
    have hb : prog.δL SB0 (barS false true) = .go Z2a (barS true true) .R := by decide
    simp only [beq_self_eq_true, if_true]
    refine LReach.cast (LReach.of_step (lstepR hb)) rfl rfl ?_ ?_
    · have t4 : es.take (4 * c + 4) = es.take (4 * c + 3 + 1) := rfl
      rw [t4, tblA_take_succ _ _ _ _ _ (by omega), tblA_take_succ _ _ _ _ _ (by omega),
        tblA_take_succ _ _ _ _ _ (by omega)]
      have t1 : es.take (4 * c + 1) = es.take (4 * c + 0 + 1) := rfl
      rw [t1, tblA_take_succ _ _ _ _ _ (by omega)]
      simp only [Nat.add_zero, g0, g1, g2, g3, hT1', entM, List.append_assoc, List.cons_append,
        List.nil_append, List.singleton_append]
    · have hd5 : 4 * c + 4 + 1 = 4 * c + 5 := rfl
      rw [hd5]
      have : tblA (es.drop (4 * c + 5)) (4 * c + 5) (4 * c + 4) (4 * c + 4) (c + 1) = Td := hTd'
      rw [this]; rfl
  · -- SB0 sets the ptr, back to `#`, then to the src entry
    have hne : (4 * c + 4 == S) = false := by simp; omega
    rw [hne]
    have hb : prog.δL SB0 (barS false false) = .go Z0 (barS true false) .L := by decide
    have hH : prog.δL Z0 sH = .go Z1 sH .R := by decide
    have hY : ∀ y ∈ T1 ++ [barS false (4 * c == S)] ++ edigM (es[4 * c]'(by omega)) (if 4 * c = S then c + 1 else 0) ++
        entM (barS false (4 * c + 1 == S)) (es[4 * c + 1]'(by omega)) (if 4 * c + 1 = S then c + 1 else 0) ++
        entM (barS false (4 * c + 2 == S)) (es[4 * c + 2]'(by omega)) (if 4 * c + 2 = S then c + 1 else 0) ++
        entM (barS false (4 * c + 3 == S)) (es[4 * c + 3]'(by omega)) (if 4 * c + 3 = S then c + 1 else 0),
        notH y = true := by
      have hd' : ∀ (e : Ent n) (k : Nat), ∀ y ∈ edigM e k, notH y = true := by
        intro e k y hy
        rcases edigM_mem e k y hy with h | ⟨b, h⟩ <;> subst h
        · rfl
        · exact dg_notH b
      intro y hy
      simp only [List.mem_append, List.mem_singleton, entM, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with (((((h | h) | h) | (h | h)) | (h | h)) | (h | h))
      · rw [← hT1] at h; exact notH_tbl _ _ _ _ _ y h
      · subst h; exact bar_notH _ _
      · exact hd' _ _ y h
      · subst h; exact bar_notH _ _
      · exact hd' _ _ y h
      · subst h; exact bar_notH _ _
      · exact hd' _ _ y h
      · subst h; exact bar_notH _ _
      · exact hd' _ _ y h
    have a3 := toH ℓ n hb walkL_Z0 hH _
      (edigM (es[4 * c + 4]'(by omega)) (if 4 * c + 4 = S then c + 1 else 0) ++ Td ++ sH :: R) hY
    have hsp := tblA_split (4 * c + 4) S (c + 1) es S hS
    simp only [beq_self_eq_true, if_true] at hsp
    have a4 := z1_walk (hd ℓ n) (tblA (es.take S) 0 (4 * c + 4) S (c + 1))
      (edigM (es[S]'hS) (c + 1) ++ tblA (es.drop (S + 1)) (S + 1) (4 * c + 4) S (c + 1) ++ sH :: R)
      (S == 4 * c + 4) (okS_tbl _ _ _ _ _ (Or.inr (by simp; omega)))
    refine LReach.cast (a3.trans (LReach.cast a4 rfl ?_ rfl rfl)) (by simp [entM]) rfl rfl rfl
    have e5 : T1 ++ [barS false (4 * c == S)] ++ edigM (es[4 * c]'(by omega)) (if 4 * c = S then c + 1 else 0) ++
        entM (barS false (4 * c + 1 == S)) (es[4 * c + 1]'(by omega)) (if 4 * c + 1 = S then c + 1 else 0) ++
        entM (barS false (4 * c + 2 == S)) (es[4 * c + 2]'(by omega)) (if 4 * c + 2 = S then c + 1 else 0) ++
        entM (barS false (4 * c + 3 == S)) (es[4 * c + 3]'(by omega)) (if 4 * c + 3 = S then c + 1 else 0) ++
        barS true false :: (edigM (es[4 * c + 4]'(by omega)) (if 4 * c + 4 = S then c + 1 else 0) ++ Td ++ sH :: R)
        = tblA es 0 (4 * c + 4) S (c + 1) ++ sH :: R := by
      rw [hW, hne]; simp [entM]
    rw [e5, hsp]
    simp [entM]

end DLBAParity.HwDec6.Loop

/-!
# S6U simStep, part 8: the zig-zag loop and its exit (state transferred, marks cleared, PAY1 on `L`).
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6

/-- One step left (writing `z'`), then a left walk (rewriting by `f`) over `blk`, ending on `x0`. -/
theorem stepWalkL {s s' : Fin p} {z z' : Sym} {f : Sym → Sym}
    (h1 : prog.δL s z = .go s' z' .L) (ls blk : List Sym) (x0 : Sym) (rs : List Sym)
    (hw : ∀ w ∈ blk, prog.δL s' w = .go s' (f w) .L) :
    LReach prog ⟨s, ls ++ x0 :: blk, z :: rs⟩ ⟨s', ls, x0 :: blk.map f ++ z' :: rs⟩ := by
  rcases List.eq_nil_or_concat blk with h0 | ⟨b, y, rfl⟩
  · subst h0
    simpa using LReach.of_step (lstepL (ls := ls) (x := x0) (rs := rs) h1)
  · have a1 := lstepL (P := prog) (ls := ls ++ x0 :: b) (x := y) (rs := rs) h1
    have a2 := lwalkL (P := prog) (s := s') (f := f) ls x0 b.reverse (z' :: rs) y (by
      intro w hw'; simp only [List.mem_cons, List.mem_reverse] at hw'
      rcases hw' with h | h
      · subst h; exact hw _ (by simp)
      · exact hw w (by simp [h]))
    have := LReach.step_trans (by simpa using a1) a2
    simpa using this

/-- Not an `L` symbol (and a used code). -/
def notL (x : Sym) : Bool := x.val != 8 && x.val != 9 && x.val != 10 && x.val != 11

/-- One step left, then a walk left to the `L` symbol at the start of the region. -/
theorem toL {s s' : Fin p} {z z' : Sym} (h1 : prog.δL s z = .go s' z' .L)
    (hw : ∀ x, notL x = true → prog.δL s' x = .go s' x .L) (ℓ : Sym) (Y rs : List Sym)
    (hY : ∀ y ∈ Y, notL y = true) :
    LReach prog ⟨s, ℓ :: Y, z :: rs⟩ ⟨s', [], ℓ :: Y ++ z' :: rs⟩ := by
  have := stepWalkL (f := id) h1 [] Y ℓ rs (fun w hw' => hw w (hY w hw'))
  simpa using this

theorem walkL_PAY1 : ∀ x, notL x = true → prog.δL PAY1 x = .go PAY1 x .L := by decide

/-- Unmarking of the one-hot digits by `CL`. -/
def unmk (x : Sym) : Sym := if x = sM0 then sD0 else x

theorem CL_ok : ∀ x, (x == sM0 || x == sD0 || x == sD1) = true → prog.δL CL x = .go CL (unmk x) .L := by
  decide

theorem notL_tbl {n : Nat} (es : List (Ent n)) (k P S c : Nat) :
    ∀ x ∈ tblA es k P S c, notL x = true :=
  tblA_pred P S c notL es k rfl (by decide) (fun j _ _ => by
    cases (j == P) <;> cases (j == S) <;> decide)

/-- **Exit of the zig-zag**: with `c = q` marks, the next one-hot digit is the `1`; clear the marks
and the src mark, walk to the `L` symbol. The table now has ptr on block `q` and no src. -/
theorem zig_final {n : Nat} (ℓ : Sym) (es : List (Ent n)) (S : Nat) (hS : S < es.length)
    (R : List Sym) :
    LReach prog (zinv ℓ es S hS (es[S]'hS).q.val R)
      ⟨PAY1, [], ℓ :: List.replicate n sD1 ++ sH ::
        tblA es 0 (4 * (es[S]'hS).q.val) es.length 0 ++ sH :: R⟩ := by
  have hsplit := tblA_split (4 * (es[S]'hS).q.val) es.length 0 es S hS
  have hne : (S == es.length) = false := by simp; omega
  have hne' : (S = es.length) = False := by simp; omega
  simp only [hne, if_neg (by omega : ¬ S = es.length)] at hsplit
  have hpre : tblA (es.take S) 0 (4 * (es[S]'hS).q.val) es.length 0 =
      tblA (es.take S) 0 (4 * (es[S]'hS).q.val) S (es[S]'hS).q.val := by
    apply tblA_congr; intro j _ h2
    simp at h2
    refine ⟨rfl, ?_, ?_⟩
    · have a : (j == es.length) = false := by simp; omega
      have b : (j == S) = false := by simp; omega
      rw [a, b]
    · intro h; omega
  have hpost : tblA (es.drop (S + 1)) (S + 1) (4 * (es[S]'hS).q.val) es.length 0 =
      tblA (es.drop (S + 1)) (S + 1) (4 * (es[S]'hS).q.val) S (es[S]'hS).q.val := by
    apply tblA_congr; intro j h1 h2
    simp at h2
    refine ⟨rfl, ?_, ?_⟩
    · have a : (j == es.length) = false := by simp; omega
      have b : (j == S) = false := by simp; omega
      rw [a, b]
    · intro h; omega
  rw [hsplit, hpre, hpost]
  unfold zinv
  have hXL := notL_tbl (es.take S) 0 (4 * (es[S]'hS).q.val) S (es[S]'hS).q.val
  generalize es[S]'hS = eS at hXL ⊢
  generalize tblA (es.take S) 0 (4 * eS.q.val) S eS.q.val = X at hXL ⊢
  generalize tblA (es.drop (S + 1)) (S + 1) (4 * eS.q.val) S eS.q.val = Tq
  generalize hpt : (S == 4 * eS.q.val) = pt
  have a1 := z2_fields (hd ℓ n ++ X ++ [barS pt true]) (ohm n eS.q.val eS.q.val ++ Tq ++ sH :: R)
    eS.d eS.s1 eS.s2 eS.dir
  have a2 := z3_marks (hd ℓ n ++ X ++ [barS pt true] ++ [dg eS.d, dg eS.s1, dg eS.s2, dg eS.dir])
    (sD1 :: List.replicate (n - 1 - eS.q.val) sD0 ++ Tq ++ sH :: R) eS.q.val
  have hw : ∀ w ∈ [dg eS.d, dg eS.s1, dg eS.s2, dg eS.dir] ++ List.replicate eS.q.val sM0,
      prog.δL CL w = .go CL (unmk w) .L := by
    intro w hw'
    apply CL_ok
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw'
    rcases hw' with (h | h | h | h) | ⟨_, h⟩ <;> subst h
    all_goals first | rfl | (rcases fin2 eS.d with h | h <;> rw [h] <;> rfl) | skip
    all_goals first | (rcases fin2 eS.s1 with h | h <;> rw [h] <;> rfl) | skip
    all_goals first | (rcases fin2 eS.s2 with h | h <;> rw [h] <;> rfl) | skip
    all_goals (rcases fin2 eS.dir with h | h <;> rw [h] <;> rfl)
  have a3 := stepWalkL (s := Z3) (s' := CL) (z := sD1) (z' := sD1) (f := unmk) (by decide)
    (hd ℓ n ++ X) ([dg eS.d, dg eS.s1, dg eS.s2, dg eS.dir] ++ List.replicate eS.q.val sM0) (barS pt true)
    (List.replicate (n - 1 - eS.q.val) sD0 ++ Tq ++ sH :: R) hw
  have hY : ∀ y ∈ List.replicate n sD1 ++ [sH] ++ X, notL y = true := by
    intro y hy
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hy
    rcases hy with (⟨_, h⟩ | h) | h
    · subst h; rfl
    · subst h; rfl
    · exact hXL y h
  have a4 := toL (s := CL) (s' := PAY1) (z := barS pt true) (z' := barS pt false)
    (by cases pt <;> decide) walkL_PAY1 ℓ (List.replicate n sD1 ++ [sH] ++ X)
    (([dg eS.d, dg eS.s1, dg eS.s2, dg eS.dir] ++ List.replicate eS.q.val sM0).map unmk ++
      sD1 :: (List.replicate (n - 1 - eS.q.val) sD0 ++ Tq ++ sH :: R)) hY
  have hu : ∀ b : Fin 2, unmk (dg b) = dg b := by decide
  have e2 : edigM eS eS.q.val ++ Tq ++ sH :: R =
      dg eS.d :: dg eS.s1 :: dg eS.s2 :: dg eS.dir :: (ohm n eS.q.val eS.q.val ++ Tq ++ sH :: R) := by
    simp [edigM]
  rw [e2]
  refine (LReach.cast a1 rfl rfl rfl (by rw [ohm_eq]; simp)).trans (a2.trans
    ((LReach.cast a3 (by simp) rfl rfl rfl).trans (LReach.cast a4 (by simp [hd]) rfl rfl ?_)))
  simp only [List.map_append, List.map_cons, List.map_replicate, hu, show unmk sM0 = sD0 from rfl,
    List.map_nil]
  simp [entM, edigM, ohm]

/-- **The whole zig-zag**: from the src entry with ptr on block 0 to `PAY1` on `L`, with the ptr on
block `q` (the target state of the entry) and no marks. -/
theorem zig_run {n : Nat} (ℓ : Sym) (es : List (Ent n)) (hlen : es.length = 4 * n) (S : Nat)
    (hS : S < es.length) (R : List Sym) :
    LReach prog (zinv ℓ es S hS 0 R)
      ⟨PAY1, [], ℓ :: List.replicate n sD1 ++ sH ::
        tblA es 0 (4 * (es[S]'hS).q.val) es.length 0 ++ sH :: R⟩ := by
  have hq := (es[S]'hS).q.isLt
  have loop : ∀ c, c ≤ (es[S]'hS).q.val → LReach prog (zinv ℓ es S hS 0 R) (zinv ℓ es S hS c R) := by
    intro c
    induction c with
    | zero => intro _; exact LReach.refl _ _
    | succ c ih =>
      intro hc
      exact (ih (by omega)).trans ((zig_A ℓ es S hS c (by omega) R).trans
        (zig_B ℓ es S hS c (by omega) R))
  exact (loop _ (Nat.le_refl _)).trans (zig_final ℓ es S hS R)

end DLBAParity.HwDec6.Loop
