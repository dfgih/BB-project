import DLBAProofs.HwDecS6Xfer

/-!
# S6U simStep, part 9: start of the transfer — remove the old ptr, put the ptr on block 0, go to
the src entry (`zinv … 0`).
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6

theorem tblA_head {n : Nat} (es : List (Ent n)) (k P S c : Nat) (h : 0 < es.length) :
    tblA es k P S c = barS (k == P) (k == S) :: (edigM (es[0]'h) (if k = S then c else 0) ++
      tblA (es.drop 1) (k + 1) P S c) := by
  cases es with
  | nil => simp at h
  | cons e es => simp [tblA, entM]

theorem tblA_split_gen {n : Nat} (P S c : Nat) (es : List (Ent n)) (k i : Nat) (hi : i < es.length) :
    tblA es k P S c = tblA (es.take i) k P S c ++
      entM (barS (k + i == P) (k + i == S)) es[i] (if k + i = S then c else 0) ++
      tblA (es.drop (i + 1)) (k + i + 1) P S c := by
  have e1 : es = es.take i ++ es[i] :: es.drop (i + 1) := by simp
  conv => lhs; rw [e1]
  rw [tblA_append]
  simp only [tblA, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi), List.append_assoc]

/-- `TR2` on the first table symbol (ptr: none, src: `S`) to `zinv … 0`. -/
theorem tr2_phase {n : Nat} (ℓ : Sym) (es : List (Ent n)) (S : Nat) (hS : S < es.length)
    (R : List Sym) :
    LReach prog ⟨TR2, hd ℓ n, tblA es 0 es.length S 0 ++ sH :: R⟩ (zinv ℓ es S hS 0 R) := by
  have h0 : 0 < es.length := by omega
  unfold zinv
  simp only [Nat.mul_zero]
  by_cases hS0 : S = 0
  · subst hS0
    have hb : prog.δL TR2 (barS false true) = .go Z2a (barS true true) .R := by decide
    rw [tblA_head es 0 es.length 0 0 h0]
    have hne : (0 == es.length) = false := by simp; omega
    simp only [hne, beq_self_eq_true, if_true]
    refine LReach.cast (LReach.of_step (lstepR hb)) rfl rfl ?_ ?_
    · simp [tblA]
    · have : tblA (es.drop 1) 1 es.length 0 0 = tblA (es.drop (0 + 1)) (0 + 1) 0 0 0 := by
        apply tblA_congr; intro j h1 h2; simp at h2
        refine ⟨?_, rfl, fun _ => rfl⟩
        have a : (j == es.length) = false := by simp; omega
        have b : (j == 0) = false := by simp; omega
        rw [a, b]
      simp only [Nat.zero_add] at this
      simpa using this
  · have hb : prog.δL TR2 (barS false false) = .go Z1 (barS true false) .R := by decide
    rw [tblA_head es 0 es.length S 0 h0]
    have hne : (0 == es.length) = false := by simp; omega
    have hne' : (0 == S) = false := by simp; omega
    simp only [hne, hne', if_neg (Ne.symm hS0)]
    have a1 := lstepR (P := prog) (ls := hd ℓ n)
      (rs := edigM (es[0]'h0) 0 ++ tblA (es.drop 1) 1 es.length S 0 ++ sH :: R) hb
    -- split the rest at S
    have hl : S - 1 < (es.drop 1).length := by simp; omega
    have hsp := tblA_split_gen es.length S 0 (es.drop 1) 1 (S - 1) hl
    have e1 : 1 + (S - 1) = S := by omega
    rw [e1] at hsp
    simp only [beq_self_eq_true, if_true, List.getElem_drop] at hsp
    have e2 : 1 + (S - 1) = S := by omega
    have hT1 : tblA ((es.drop 1).take (S - 1)) 1 es.length S 0 = tblA ((es.drop 1).take (S - 1)) 1 0 S 0 := by
      apply tblA_congr'
      · intro j h1 h2; simp at h2; omega
      · exact Or.inr (Or.inr rfl)
    have hT2 : tblA ((es.drop 1).drop (S - 1 + 1)) (S + 1) es.length S 0 = tblA (es.drop (S + 1)) (S + 1) 0 S 0 := by
      have : (es.drop 1).drop (S - 1 + 1) = es.drop (S + 1) := by simp; congr 1; omega
      rw [this]; apply tblA_congr'
      · intro j h1 h2; simp at h2; omega
      · exact Or.inr (Or.inr rfl)
    have hne2 : (S == es.length) = false := by simp; omega
    rw [hsp, hT1, hT2, hne2] at a1
    have hok : ∀ x ∈ edigM (es[0]'h0) 0 ++ tblA ((es.drop 1).take (S - 1)) 1 0 S 0, okS x = true := by
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · rcases edigM_mem _ _ x h with h' | ⟨b, h'⟩ <;> subst h'
        · rfl
        · rcases fin2 b with rfl | rfl <;> rfl
      · exact okS_tbl _ _ _ _ _ (Or.inr (by simp; omega)) x h
    have a2 := z1_walk (hd ℓ n ++ [barS true false])
      (edigM (es[0]'h0) 0 ++ tblA ((es.drop 1).take (S - 1)) 1 0 S 0)
      (edigM (es[S]'hS) 0 ++ tblA (es.drop (S + 1)) (S + 1) 0 S 0 ++ sH :: R) false hok
    have e3 : es[1 + (S - 1)]'(by omega) = es[S]'hS := by simp [e2]
    rw [hsp, hT1, hT2, hne2]
    simp only [e3]
    rw [e3] at a1
    refine LReach.step_trans (by simpa [entM] using a1) (LReach.cast a2 rfl (by simp [entM]) ?_ rfl)
    have hne3 : (S == 0) = false := by simp; omega
    rw [hne3]
    have htk : 0 < (es.take S).length := by simp; omega
    rw [tblA_head (es.take S) 0 0 S 0 htk]
    simp [List.take_drop, hS0]
    refine ⟨by rw [hne'], ?_⟩
    rw [← List.drop_one, ← List.drop_one, List.drop_take]

theorem walkL_TRp : ∀ x, okP x = true → prog.δL TRp x = .go TRp x .L := by decide

theorem tblA_ptr_irrel {n : Nat} (es : List (Ent n)) (k P P' S c : Nat)
    (h : P < k ∨ k + es.length ≤ P) (h' : P' < k ∨ k + es.length ≤ P') :
    tblA es k P S c = tblA es k P' S c := by
  apply tblA_congr'
  · intro j h1 h2; omega
  · exact Or.inr (Or.inr rfl)

/-- **Start of the transfer**: from `BK` on the src bar (ptr on `P`, the first entry of the src
block) to `TR2` on the first table symbol, with the ptr removed. -/
theorem tr_phase {n : Nat} (ℓ : Sym) (es : List (Ent n)) (S : Nat) (hS : S < es.length) (P : Nat)
    (hP : P ≤ S) (R : List Sym) :
    LReach prog ⟨BK, hd ℓ n ++ tblA (es.take S) 0 P S 0,
        barS (S == P) true :: edigM (es[S]'hS) 0 ++ tblA (es.drop (S + 1)) (S + 1) P S 0 ++ sH :: R⟩
      ⟨TR2, hd ℓ n, tblA es 0 es.length S 0 ++ sH :: R⟩ := by
  have hsp := tblA_split es.length S 0 es S hS
  have hne : (S == es.length) = false := by simp; omega
  simp only [beq_self_eq_true, if_true, hne] at hsp
  have hTq : tblA (es.drop (S + 1)) (S + 1) es.length S 0 = tblA (es.drop (S + 1)) (S + 1) P S 0 :=
    tblA_ptr_irrel _ _ _ _ _ _ (Or.inr (by simp; omega)) (Or.inl (by omega))
  rw [hsp, hTq]
  have tl : (es.take S).length = S := by simp; omega
  by_cases hSP : S = P
  · subst hSP
    have hTp : tblA (es.take S) 0 es.length S 0 = tblA (es.take S) 0 S S 0 :=
      tblA_ptr_irrel _ _ _ _ _ _ (Or.inr (by omega)) (Or.inr (by omega))
    rw [hTp]
    simp only [beq_self_eq_true]
    have hb : prog.δL BK (barS true true) = .go TR1 (barS false true) .L := by decide
    have hH : prog.δL TR1 sH = .go TR2 sH .R := by decide
    have a := toH ℓ n hb walkL_TR1 hH (tblA (es.take S) 0 S S 0)
      (edigM (es[S]'hS) 0 ++ tblA (es.drop (S + 1)) (S + 1) S S 0 ++ sH :: R) (notH_tbl _ _ _ _ _)
    exact LReach.cast a rfl (by simp) rfl (by simp [entM])
  · have hne2 : (S == P) = false := by simp; omega
    rw [hne2]
    have hPl : P < (es.take S).length := by omega
    have hs2 := tblA_split_gen P S 0 (es.take S) 0 P hPl
    have hs3 := tblA_split_gen es.length S 0 (es.take S) 0 P hPl
    simp only [Nat.zero_add, beq_self_eq_true, List.take_take, Nat.min_eq_left hP,
      List.getElem_take] at hs2 hs3
    have hneP : (P == S) = false := by simp; omega
    have hneL : (P == es.length) = false := by simp; omega
    have hPS : ¬ P = S := by omega
    simp only [hneP, hneL, if_neg hPS] at hs2 hs3
    have hA : tblA (es.take P) 0 es.length S 0 = tblA (es.take P) 0 P S 0 :=
      tblA_ptr_irrel _ _ _ _ _ _ (Or.inr (by simp; omega)) (Or.inr (by simp; omega))
    have hB : tblA ((es.take S).drop (P + 1)) (P + 1) es.length S 0 =
        tblA ((es.take S).drop (P + 1)) (P + 1) P S 0 :=
      tblA_ptr_irrel _ _ _ _ _ _ (Or.inr (by simp; omega)) (Or.inl (by omega))
    rw [hs3, hA, hB]
    rw [hs2]
    -- BK steps left off the src bar, TRp walks to the ptr bar
    have hb1 : prog.δL BK (barS false true) = .go TRp (barS false true) .L := by decide
    have hw : ∀ w ∈ edigM (es[P]'(by omega)) 0 ++ tblA ((es.take S).drop (P + 1)) (P + 1) P S 0,
        prog.δL TRp w = .go TRp (id w) .L := by
      intro w hw'
      apply walkL_TRp
      rcases List.mem_append.1 hw' with h | h
      · rcases edigM_mem _ _ w h with h' | ⟨b, h'⟩ <;> subst h'
        · rfl
        · rcases fin2 b with rfl | rfl <;> rfl
      · exact okP_tbl _ _ _ _ _ (Or.inl (by omega)) w h
    have a1 := stepWalkL hb1 (hd ℓ n ++ tblA (es.take P) 0 P S 0)
      (edigM (es[P]'(by omega)) 0 ++ tblA ((es.take S).drop (P + 1)) (P + 1) P S 0) (barS true false)
      (edigM (es[S]'hS) 0 ++ tblA (es.drop (S + 1)) (S + 1) P S 0 ++ sH :: R) hw
    have hb2 : prog.δL TRp (barS true false) = .go TR1 (barS false false) .L := by decide
    have hH : prog.δL TR1 sH = .go TR2 sH .R := by decide
    have a2 := toH ℓ n hb2 walkL_TR1 hH (tblA (es.take P) 0 P S 0)
      ((edigM (es[P]'(by omega)) 0 ++ tblA ((es.take S).drop (P + 1)) (P + 1) P S 0).map id ++
        barS false true :: (edigM (es[S]'hS) 0 ++ tblA (es.drop (S + 1)) (S + 1) P S 0 ++ sH :: R))
      (notH_tbl _ _ _ _ _)
    exact LReach.cast (a1.trans a2)
      (by simp only [entM, List.cons_append, List.append_assoc, List.map_id])
      (by simp only [entM, List.cons_append, List.append_assoc, List.map_id]) rfl
      (by simp only [entM, List.cons_append, List.append_assoc, List.map_id])

end DLBAParity.HwDec6.Loop

/-!
# S6U simStep, part 10: glue — the read-half table pieces (`TP`, `blk4`, `TQ`, `skp`) in `tblA` form.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6

theorem entM_zero {n : Nat} (b : Sym) (e : Ent n) : entM b e 0 = ent b e := by
  simp [entM, ent, edigM_zero]

/-- The loop-head table (ptr on `P`, no src) around the ptr block. -/
theorem tbl_blk {n : Nat} (es : List (Ent n)) (P : Nat) (h : P + 4 ≤ es.length) :
    tblA es 0 P es.length 0 = tblA (es.take P) 0 P es.length 0 ++
      blk4 sBP sB sB sB (es[P]'(by omega)) (es[P + 1]'(by omega)) (es[P + 2]'(by omega))
        (es[P + 3]'(by omega)) ++ tblA (es.drop (P + 4)) (P + 4) P es.length 0 := by
  rw [tblA_split P es.length 0 es P (by omega)]
  rw [tblA_drop es (P + 1) P es.length 0 (by omega), tblA_drop es (P + 2) P es.length 0 (by omega),
    tblA_drop es (P + 3) P es.length 0 (by omega)]
  have a : (P == es.length) = false := by simp; omega
  have b1 : (P + 1 == P) = false := by simp
  have b2 : (P + 2 == P) = false := by simp
  have b3 : (P + 3 == P) = false := by simp
  have c1 : (P + 1 == es.length) = false := by simp; omega
  have c2 : (P + 2 == es.length) = false := by simp; omega
  have c3 : (P + 3 == es.length) = false := by simp; omega
  simp only [beq_self_eq_true, a, b1, b2, b3, c1, c2, c3, ite_self, entM_zero, blk4, List.append_assoc]
  rfl

theorem tblA_plain {n : Nat} (P S : Nat) :
    ∀ (es : List (Ent n)) (k : Nat), (P < k ∨ k + es.length ≤ P) → (S < k ∨ k + es.length ≤ S) →
      ∀ x ∈ tblA es k P S 0, isPlain x = true
  | [], _, _, _, x, hx => by simp [tblA] at hx
  | e :: es, k, hP, hS, x, hx => by
    have a : (k == P) = false := by simp at hP ⊢; omega
    have b : (k == S) = false := by simp at hS ⊢; omega
    simp only [tblA, a, b, ite_self, entM_zero, List.mem_append] at hx
    rcases hx with h | h
    · exact ent_plain e x h
    · exact tblA_plain P S es (k + 1) (by simp at hP ⊢; omega) (by simp at hS ⊢; omega) x h

/-- Moving the `len`-rendered (no src) prefix to the src-rendered one. -/
theorem pre_eq {n : Nat} (es : List (Ent n)) (P S : Nat) (hPS : P ≤ S) :
    tblA (es.take P) 0 P es.length 0 = tblA (es.take P) 0 P S 0 := by
  apply tblA_congr; intro j _ h2; simp at h2
  refine ⟨rfl, ?_, fun _ => by simp⟩
  have a : (j == es.length) = false := by simp; omega
  have b : (j == S) = false := by simp; omega
  rw [a, b]

theorem post_eq {n : Nat} (es : List (Ent n)) (P S k : Nat) (hS : S < k) :
    tblA (es.drop k) k P es.length 0 = tblA (es.drop k) k P S 0 := by
  apply tblA_congr; intro j h1 h2; simp at h2
  refine ⟨rfl, ?_, fun _ => by simp⟩
  have a : (j == es.length) = false := by simp; omega
  have b : (j == S) = false := by simp; omega
  rw [a, b]

/-- The read half's pieces, in `tblA` form (src `S = P + r`). -/
theorem skp_eq {n : Nat} (es : List (Ent n)) (P : Nat) (h : P + 4 ≤ es.length) (r : Fin 4) :
    tblA (es.take P) 0 P es.length 0 ++
        (skp r (es[P]'(by omega)) (es[P + 1]'(by omega)) (es[P + 2]'(by omega)) (es[P + 3]'(by omega))).1 =
      tblA (es.take (P + r.val)) 0 P (P + r.val) 0 ++ [barS (P + r.val == P) true] ∧
    (skp r (es[P]'(by omega)) (es[P + 1]'(by omega)) (es[P + 2]'(by omega)) (es[P + 3]'(by omega))).2 ++
        tblA (es.drop (P + 4)) (P + 4) P es.length 0 =
      edigM (es[P + r.val]'(by have := r.isLt; omega)) 0 ++
        tblA (es.drop (P + r.val + 1)) (P + r.val + 1) P (P + r.val) 0 := by
  have b1 : (P + 1 == P) = false := by simp
  have b2 : (P + 2 == P) = false := by simp
  have b3 : (P + 3 == P) = false := by simp
  rcases r with ⟨r, hr⟩
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
  · simp only [skp, Nat.add_zero, if_true]
    refine ⟨by rw [pre_eq es P P (Nat.le_refl _), beq_self_eq_true]; rfl, ?_⟩
    rw [tblA_drop es (P + 1) P P 0 (by omega), tblA_drop es (P + 2) P P 0 (by omega),
      tblA_drop es (P + 3) P P 0 (by omega), post_eq es P P (P + 4) (by omega)]
    have c1 : ¬ P + 1 = P := by omega
    have c2 : ¬ P + 2 = P := by omega
    have c3 : ¬ P + 3 = P := by omega
    simp only [b1, b2, b3, if_neg c1, if_neg c2, if_neg c3, entM_zero, edigM_zero, ent, List.append_assoc,
      List.cons_append]
    rfl
  · simp only [skp, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [tblA_take_succ es P P (P + 1) 0 (by omega), pre_eq es P (P + 1) (by omega)]
      have c0 : (P == P + 1) = false := by simp
      simp only [beq_self_eq_true, c0, b1, if_neg (by omega : ¬ P = P + 1), entM_zero, List.append_assoc]
      rfl
    · rw [tblA_drop es (P + 2) P (P + 1) 0 (by omega), tblA_drop es (P + 3) P (P + 1) 0 (by omega),
        post_eq es P (P + 1) (P + 4) (by omega)]
      have c2 : (P + 2 == P + 1) = false := by simp
      have c3 : (P + 3 == P + 1) = false := by simp
      simp only [b2, b3, c2, c3, if_neg (by omega : ¬ P + 2 = P + 1), if_neg (by omega : ¬ P + 3 = P + 1),
        entM_zero, edigM_zero, ent, List.append_assoc, List.cons_append]
      rfl
  · simp only [skp, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · have t : es.take (P + 2) = es.take (P + 1 + 1) := rfl
      rw [t, tblA_take_succ es (P + 1) P (P + 2) 0 (by omega), tblA_take_succ es P P (P + 2) 0 (by omega),
        pre_eq es P (P + 2) (by omega)]
      have c0 : (P == P + 2) = false := by simp
      have c1 : (P + 1 == P + 2) = false := by simp
      simp only [beq_self_eq_true, c0, c1, b1, b2, if_neg (by omega : ¬ P = P + 2),
        if_neg (by omega : ¬ P + 1 = P + 2), entM_zero, List.append_assoc]
      rfl
    · rw [tblA_drop es (P + 3) P (P + 2) 0 (by omega), post_eq es P (P + 2) (P + 4) (by omega)]
      have c3 : (P + 3 == P + 2) = false := by simp
      simp only [b3, c3, if_neg (by omega : ¬ P + 3 = P + 2), entM_zero, edigM_zero, ent, List.append_assoc,
        List.cons_append]
      rfl
  · simp only [skp, Nat.reduceEqDiff, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · have t : es.take (P + 3) = es.take (P + 2 + 1) := rfl
      have t2 : es.take (P + 2) = es.take (P + 1 + 1) := rfl
      rw [t, tblA_take_succ es (P + 2) P (P + 3) 0 (by omega), t2,
        tblA_take_succ es (P + 1) P (P + 3) 0 (by omega), tblA_take_succ es P P (P + 3) 0 (by omega),
        pre_eq es P (P + 3) (by omega)]
      have c0 : (P == P + 3) = false := by simp
      have c1 : (P + 1 == P + 3) = false := by simp
      have c2 : (P + 2 == P + 3) = false := by simp
      simp only [beq_self_eq_true, c0, c1, c2, b1, b2, b3, if_neg (by omega : ¬ P = P + 3),
        if_neg (by omega : ¬ P + 1 = P + 3), if_neg (by omega : ¬ P + 2 = P + 3), entM_zero, List.append_assoc]
      rfl
    · rw [post_eq es P (P + 3) (P + 4) (by omega)]
      simp only [edigM_zero]

end DLBAParity.HwDec6.Loop

/-!
# S6U simStep, part 11: the composed read half (loop head → SIM writer) and the composed transfer
(src bar → `PAY1` on `L`).
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6

/-- **Read half, composed**: from the loop head to the SIM writer (or `VERD`), the src entry
`S = 4 cur + r` read. -/
theorem read_half {n : Nat} (ℓ : Sym) (hℓ : ℓ = sL ∨ ℓ = sLm) (es : List (Ent n)) (P : Nat)
    (hP : P + 4 ≤ es.length) (r : Fin 4) (SIM Spre Spost : List Sym) (y : Sym) (hy : gopOK y = true)
    (hS : ∀ x ∈ Spre, gopOK x = true)
    (hfind : ∀ X, LReach prog ⟨sc, X ++ [sH], SIM⟩ ⟨GOPf r, X ++ Spre, y :: Spost⟩)
    (hd1 : (es[P + r.val]'(by have := r.isLt; omega)).d = 1) :
    LReach prog ⟨GOL, [], hd ℓ n ++ tblA es 0 P es.length 0 ++ sH :: SIM⟩
      ⟨if okb r (es[P + r.val]'(by have := r.isLt; omega)).s1 (es[P + r.val]'(by have := r.isLt; omega)).s2
          (es[P + r.val]'(by have := r.isLt; omega)).dir
        then SWf (wrOf r (es[P + r.val]'(by have := r.isLt; omega)).s1) (es[P + r.val]'(by have := r.isLt; omega)).dir
        else VERD,
       hd ℓ n ++ tblA (es.take (P + r.val)) 0 P (P + r.val) 0 ++ [barS (P + r.val == P) true] ++
         [dg 1, dg (es[P + r.val]'(by have := r.isLt; omega)).s1, dg (es[P + r.val]'(by have := r.isLt; omega)).s2,
          dg (es[P + r.val]'(by have := r.isLt; omega)).dir],
       oh n (es[P + r.val]'(by have := r.isLt; omega)).q.val ++
         tblA (es.drop (P + r.val + 1)) (P + r.val + 1) P (P + r.val) 0 ++ Spre ++ y :: Spost⟩ := by
  have hpl1 := tblA_plain P es.length (es.take P) 0 (Or.inr (by simp; omega)) (Or.inr (by simp; omega))
  have hpl2 := tblA_plain P es.length (es.drop (P + 4)) (P + 4) (Or.inl (by omega)) (Or.inr (by simp; omega))
  have a1 := to_RD ℓ hℓ r _ _ hpl1 hpl2 (es[P]'(by omega)) (es[P + 1]'(by omega)) (es[P + 2]'(by omega))
    (es[P + 3]'(by omega)) SIM Spre Spost y hy hS hfind
  obtain ⟨e1, e2⟩ := skp_eq es P hP r
  rw [tbl_blk es P hP]
  have a2 := read_fields r (es[P + r.val]'(by have := r.isLt; omega)).s1 (es[P + r.val]'(by have := r.isLt; omega)).s2
    (es[P + r.val]'(by have := r.isLt; omega)).dir
    (hd ℓ n ++ tblA (es.take (P + r.val)) 0 P (P + r.val) 0 ++ [barS (P + r.val == P) true])
    (oh n (es[P + r.val]'(by have := r.isLt; omega)).q.val ++
         tblA (es.drop (P + r.val + 1)) (P + r.val + 1) P (P + r.val) 0 ++ Spre ++ y :: Spost)
  refine LReach.cast (a1.trans (LReach.cast a2 ?_ ?_ rfl rfl)) (by simp) (by simp) rfl ?_
  · simp only [List.append_assoc]; rw [e1]
  · have := congrArg (· ++ Spre ++ y :: Spost) e2
    simp only [List.append_assoc] at this ⊢
    rw [this]; simp [edigM, hd1, oh, ohm]
  · simp

/-- **Transfer, composed**: from `BK` on the src bar to `PAY1` on `L`, ptr on the target block. -/
theorem xfer {n : Nat} (ℓ : Sym) (es : List (Ent n)) (hlen : es.length = 4 * n) (S : Nat)
    (hS : S < es.length) (P : Nat) (hP : P ≤ S) (R : List Sym) :
    LReach prog ⟨BK, hd ℓ n ++ tblA (es.take S) 0 P S 0,
        barS (S == P) true :: edigM (es[S]'hS) 0 ++ tblA (es.drop (S + 1)) (S + 1) P S 0 ++ sH :: R⟩
      ⟨PAY1, [], hd ℓ n ++ tblA es 0 (4 * (es[S]'hS).q.val) es.length 0 ++ sH :: R⟩ := by
  have := (tr_phase ℓ es S hS P hP R).trans ((tr2_phase ℓ es S hS R).trans (zig_run ℓ es hlen S hS R))
  exact LReach.cast this rfl rfl rfl (by simp [hd])

end DLBAParity.HwDec6.Loop

/-!
# S6U simStep, part 12: one simulated step, head on the LEFT end cell (class `lend`), exact w.r.t.
`Machine.step` of the decoded machine.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6

/-- The code of a table: entry `4 s + r` is the entry of state `s`, class `r`. -/
def code {n : Nat} (es : List (Ent n)) (hlen : es.length = 4 * n) : Fin n → Fin 4 → Ent n :=
  fun s r => es[4 * s.val + r.val]'(by have := s.isLt; have := r.isLt; omega)

theorem plain_notMk : ∀ x, isPlain x = true → notMk x = true := by decide
theorem plain_bk : ∀ x, isPlain x = true → bkOK x = true := by decide

theorem oh_plain (n q : Nat) : ∀ x ∈ oh n q, isPlain x = true := by
  intro x hx
  simp only [oh, List.mem_append, List.mem_cons, List.mem_replicate] at hx
  rcases hx with ⟨_, h⟩ | h | ⟨_, h⟩ <;> subst h <;> rfl

theorem simS_zero (t : List (Fin 2)) : simS 0 t = md 0 :: (t ++ [0]).map dg := by
  simp [simS]

theorem simS_one (a : Fin 2) (t : List (Fin 2)) : simS 1 (a :: t) = dg 0 :: md a :: (t ++ [0]).map dg := by
  simp [simS]

/-- **One simulated step, class lend.** -/
theorem sim_lend {n : Nat} (ℓ : Sym) (hℓ : ℓ = sL ∨ ℓ = sLm) (es : List (Ent n))
    (hlen : es.length = 4 * n) (cur : Fin n) (t : List (Fin 2)) (ht : t.length = n)
    (c' : Config n) (hstep : step (decode (code es hlen)) ⟨cur, 0, t⟩ = some c') (W : List Sym) :
    LReach prog ⟨GOL, [], hd ℓ n ++ tblA es 0 (4 * cur.val) es.length 0 ++ sH :: simS 0 t ++ W⟩
      ⟨PAY1, [], hd ℓ n ++ tblA es 0 (4 * c'.state.val) es.length 0 ++ sH :: simS c'.head c'.tape ++ W⟩ := by
  have hP : 4 * cur.val + 4 ≤ es.length := by have := cur.isLt; omega
  rw [step_lend] at hstep
  have e0 : code es hlen cur 0 = es[4 * cur.val + (0 : Fin 4).val]'(by omega) := rfl
  rw [e0] at hstep
  generalize hE : es[4 * cur.val + (0 : Fin 4).val]'(by omega) = e at hstep
  split at hstep
  · rename_i hok
    obtain ⟨hd1, hok⟩ := hok
    cases hstep
    -- the entry is (1, lend, R): s1 = s2 = 0, dir = 1
    have hfs : e.s1 = 0 ∧ e.s2 = 0 ∧ e.dir = 1 := by
      revert hok; rcases fin2 e.s1 with h1 | h1 <;> rcases fin2 e.s2 with h2 | h2 <;>
        rcases fin2 e.dir with h3 | h3 <;> simp [h1, h2, h3, okb]
    obtain ⟨hs1, hs2, hdr⟩ := hfs
    obtain ⟨a, t', rfl⟩ : ∃ a t', t = a :: t' := by
      cases t with
      | nil => simp at ht; have := cur.isLt; omega
      | cons a t' => exact ⟨a, t', rfl⟩
    rw [simS_zero, simS_one]
    have hd1' : (es[4 * cur.val + (0 : Fin 4).val]'(by omega)).d = 1 := by rw [hE]; exact hd1
    have r1 := read_half ℓ hℓ es (4 * cur.val) hP 0 (md 0 :: ((a :: t') ++ [0]).map dg ++ W) []
      (md 0 :: ((a :: t') ++ [0]).map dg ++ W) sH (by decide) (by simp)
      (fun X => LReach.cast (find_lend X (((a :: t') ++ [0]).map dg ++ W)) rfl rfl (List.append_nil X).symm rfl) hd1'
    simp only [hE, hok, hs1, hs2, hdr, if_true, show wrOf 0 0 = 0 from rfl] at r1
    have hU : ∀ u ∈ oh n e.q.val ++ tblA (es.drop (4 * cur.val + (0 : Fin 4).val + 1))
        (4 * cur.val + (0 : Fin 4).val + 1) (4 * cur.val) (4 * cur.val + (0 : Fin 4).val) 0 ++ [sH],
        isPlain u = true ∨ u = sH := by
      intro u hu
      rcases List.mem_append.1 hu with h | h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl (oh_plain _ _ u h)
        · exact Or.inl (tblA_plain _ _ _ _ (Or.inl (by simp)) (Or.inl (by simp)) u h)
      · simp at h; exact Or.inr h
    have w1 := write_R 0 0 a
      (hd ℓ n ++ tblA (es.take (4 * cur.val + (0 : Fin 4).val)) 0 (4 * cur.val) (4 * cur.val + (0 : Fin 4).val) 0)
      [dg 1, dg 0, dg 0, dg 1]
      (oh n e.q.val ++ tblA (es.drop (4 * cur.val + (0 : Fin 4).val + 1))
        (4 * cur.val + (0 : Fin 4).val + 1) (4 * cur.val) (4 * cur.val + (0 : Fin 4).val) 0 ++ [sH])
      ((t' ++ [0]).map dg ++ W) (barS (4 * cur.val + (0 : Fin 4).val == 4 * cur.val) true)
      (fun u hu => match hU u hu with | .inl h => plain_notMk u h | .inr h => by subst h; rfl)
      (fun u hu => match hU u hu with | .inl h => plain_bk u h | .inr h => by subst h; rfl)
      (by intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with h | h | h | h <;> subst h <;> rfl)
    have x1 := xfer ℓ es hlen (4 * cur.val + (0 : Fin 4).val) (by omega) (4 * cur.val) (by simp)
      (dg (wv 0 0) :: md a :: ((t' ++ [0]).map dg ++ W))
    simp only [hE] at x1
    refine LReach.cast (r1.trans ((LReach.cast w1 ?_ ?_ rfl rfl).trans (LReach.cast x1 rfl ?_ rfl rfl)))
      (by simp) (by simp) rfl ?_
    · simp [hs1, hs2] at *
    · simp
    · simp [edigM, hd1, hs1, hs2, hdr, oh, ohm]
    · simp [wv]
  · simp at hstep

end DLBAParity.HwDec6.Loop

/-!
# S6U simStep, part 13: the generic simulated step (read + write-hypothesis + transfer), and the
SIM-region shapes.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6

/-- The SIM region from any decomposition of the marker list `0 :: t ++ [0]`. -/
theorem simS_split (t P Q : List (Fin 2)) (x : Fin 2) (hc : (0 : Fin 2) :: t ++ [0] = P ++ x :: Q) :
    simS P.length t = P.map dg ++ md x :: Q.map dg := by
  unfold simS
  simp only [List.cons_append] at hc
  simp only [List.cons_append, hc]
  simp [List.take_append, List.drop_append, List.getD]

/-- `write_L` with the left neighbour hidden in a nonempty list. -/
theorem write_L' (w : Fin 3) (x y : Fin 2) (Lsrc Mid UZ V : List Sym) (sb : Sym) (hne : UZ ≠ [])
    (hU : ∀ u ∈ UZ, notMk u = true) (hUb : ∀ u ∈ UZ, bkOK u = true)
    (hM : ∀ u ∈ Mid, bkOK u = true) :
    LReach prog ⟨SWf w 0, Lsrc ++ sb :: Mid, UZ ++ dg y :: md x :: V⟩
      ⟨BK, Lsrc, sb :: Mid ++ UZ ++ md y :: dg (wv w x) :: V⟩ := by
  rcases List.eq_nil_or_concat UZ with h | ⟨U, z, rfl⟩
  · exact absurd h hne
  · have := write_L w x y Lsrc Mid U V sb z (by simpa using hU) (by simpa using hUb) hM
    simpa using this

/-- **The generic simulated step**: read half + a write phase (given as hypothesis) + transfer. -/
theorem sim_gen {n : Nat} (ℓ : Sym) (hℓ : ℓ = sL ∨ ℓ = sLm) (es : List (Ent n))
    (hlen : es.length = 4 * n) (cur : Fin n) (r : Fin 4) (e : Ent n)
    (hE : es[4 * cur.val + r.val]'(by have := cur.isLt; have := r.isLt; omega) = e)
    (hd1 : e.d = 1) (hok : okb r e.s1 e.s2 e.dir = true)
    (SIM Spre Spost R : List Sym) (y : Sym) (hy : gopOK y = true) (hS : ∀ x ∈ Spre, gopOK x = true)
    (hfind : ∀ X, LReach prog ⟨sc, X ++ [sH], SIM⟩ ⟨GOPf r, X ++ Spre, y :: Spost⟩)
    (hwr : ∀ (Lsrc T : List Sym) (sb : Sym), (∀ u ∈ T, isPlain u = true) →
      LReach prog ⟨SWf (wrOf r e.s1) e.dir, Lsrc ++ sb :: [dg 1, dg e.s1, dg e.s2, dg e.dir],
          T ++ Spre ++ y :: Spost⟩
        ⟨BK, Lsrc, sb :: [dg 1, dg e.s1, dg e.s2, dg e.dir] ++ T ++ sH :: R⟩) :
    LReach prog ⟨GOL, [], hd ℓ n ++ tblA es 0 (4 * cur.val) es.length 0 ++ sH :: SIM⟩
      ⟨PAY1, [], hd ℓ n ++ tblA es 0 (4 * e.q.val) es.length 0 ++ sH :: R⟩ := by
  have hP : 4 * cur.val + 4 ≤ es.length := by have := cur.isLt; omega
  have hd1' : (es[4 * cur.val + r.val]'(by have := r.isLt; omega)).d = 1 := by rw [hE]; exact hd1
  have r1 := read_half ℓ hℓ es (4 * cur.val) hP r SIM Spre Spost y hy hS hfind hd1'
  simp only [hE, hok, if_true] at r1
  have hT : ∀ u ∈ oh n e.q.val ++ tblA (es.drop (4 * cur.val + r.val + 1))
      (4 * cur.val + r.val + 1) (4 * cur.val) (4 * cur.val + r.val) 0, isPlain u = true := by
    intro u hu
    rcases List.mem_append.1 hu with h | h
    · exact oh_plain _ _ u h
    · exact tblA_plain _ _ _ _ (Or.inl (by omega)) (Or.inl (by omega)) u h
  have w1 := hwr (hd ℓ n ++ tblA (es.take (4 * cur.val + r.val)) 0 (4 * cur.val) (4 * cur.val + r.val) 0)
    _ (barS (4 * cur.val + r.val == 4 * cur.val) true) hT
  have x1 := xfer ℓ es hlen (4 * cur.val + r.val) (by have := r.isLt; omega) (4 * cur.val) (by omega) R
  simp only [hE] at x1
  refine LReach.cast (r1.trans ((LReach.cast w1 ?_ ?_ rfl rfl).trans (LReach.cast x1 rfl ?_ rfl rfl)))
    (by simp) (by simp) rfl rfl
  · simp
  · simp
  · simp [edigM, hd1, oh, ohm]

end DLBAParity.HwDec6.Loop

/-!
# S6U simStep, part 14: the interior-head step (both directions) and the right-end step.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6

theorem sH_mk : notMk sH = true ∧ bkOK sH = true := by decide
theorem plain_mkbk : ∀ x, isPlain x = true → notMk x = true ∧ bkOK x = true := by decide
theorem gopW_eq : ∀ a : Fin 2, (gopW a : Fin p) = GOPf (clsW a) := by decide
theorem wv_mid : ∀ a s : Fin 2, wv (wrOf (clsW a) s) a = s := by decide
theorem sH_gop : gopOK sH = true := by decide

theorem good_list (T : List Sym) (hT : ∀ u ∈ T, isPlain u = true) (L : List (Fin 2)) :
    ∀ u ∈ T ++ sH :: L.map dg, notMk u = true ∧ bkOK u = true := by
  intro u hu
  simp only [List.mem_append, List.mem_cons, List.mem_map] at hu
  rcases hu with h | h | ⟨b, _, rfl⟩
  · exact plain_mkbk u (hT u h)
  · subst h; exact sH_mk
  · exact plain_mkbk _ (dg_plain b)

theorem fields_bk (a b c d : Fin 2) : ∀ u ∈ [dg a, dg b, dg c, dg d], bkOK u = true := by
  intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with h | h | h | h <;> subst h <;> exact (plain_mkbk _ (dg_plain _)).2

theorem dgs_gop (L : List (Fin 2)) : ∀ x ∈ sH :: L.map dg, gopOK x = true := by
  intro x hx; simp only [List.mem_cons, List.mem_map] at hx
  rcases hx with h | ⟨b, _, rfl⟩
  · subst h; decide
  · exact dg_gop b

theorem last_split (A : List (Fin 2)) : ∃ P y, (0 : Fin 2) :: A = P ++ [y] := by
  rcases List.eq_nil_or_concat ((0 : Fin 2) :: A) with h | ⟨P, y, h⟩
  · simp at h
  · exact ⟨P, y, by simpa using h⟩

/-- **One simulated step, interior head.** -/
theorem sim_mid {n : Nat} (ℓ : Sym) (hℓ : ℓ = sL ∨ ℓ = sLm) (es : List (Ent n))
    (hlen : es.length = 4 * n) (cur : Fin n) (A B : List (Fin 2)) (a : Fin 2)
    (c' : Config n) (hstep : step (decode (code es hlen)) ⟨cur, A.length + 1, A ++ a :: B⟩ = some c')
    (W : List Sym) :
    LReach prog ⟨GOL, [], hd ℓ n ++ tblA es 0 (4 * cur.val) es.length 0 ++ sH ::
        (simS (A.length + 1) (A ++ a :: B) ++ W)⟩
      ⟨PAY1, [], hd ℓ n ++ tblA es 0 (4 * c'.state.val) es.length 0 ++ sH :: (simS c'.head c'.tape ++ W)⟩ := by
  rw [step_mid] at hstep
  have e0 : code es hlen cur (clsW a) = es[4 * cur.val + (clsW a).val]'(by have := cur.isLt; have := (clsW a).isLt; omega) := rfl
  rw [e0] at hstep
  generalize hE : es[4 * cur.val + (clsW a).val]'(by have := cur.isLt; have := (clsW a).isLt; omega) = e at hstep
  split at hstep
  · rename_i hok
    obtain ⟨hd1, hok⟩ := hok
    cases hstep
    obtain ⟨c, C, hcC⟩ : ∃ c C, B ++ [(0 : Fin 2)] = c :: C := by
      cases B with
      | nil => exact ⟨0, [], rfl⟩
      | cons b B' => exact ⟨b, B' ++ [0], rfl⟩
    have hs0 : simS (A.length + 1) (A ++ a :: B) = dg 0 :: A.map dg ++ md a :: dg c :: C.map dg := by
      have := simS_split (A ++ a :: B) (0 :: A) (c :: C) a (by simp [← hcC])
      simpa using this
    rw [hs0]
    have hfind : ∀ X, LReach prog ⟨sc, X ++ [sH], dg 0 :: A.map dg ++ md a :: dg c :: C.map dg ++ W⟩
        ⟨GOPf (clsW a), X ++ (sH :: dg 0 :: A.map dg), md a :: (dg c :: C.map dg ++ W)⟩ := by
      intro X
      have := find_mid (X ++ [sH]) A a c (C.map dg ++ W)
      rw [gopW_eq] at this
      exact LReach.cast this (by simp) (by simp) (by simp) (by simp)
    have hSp : ∀ x ∈ sH :: dg 0 :: A.map dg, gopOK x = true := by
      have := dgs_gop (0 :: A); simpa using this
    rcases fin2 e.dir with hdr | hdr
    · -- move left
      obtain ⟨P, y0, hPy⟩ := last_split A
      have hPl : P.length = A.length := by
        have := congrArg List.length hPy; simp at this; omega
      have hs1 : simS A.length (A ++ e.s1 :: B) = P.map dg ++ md y0 :: dg e.s1 :: (B ++ [0]).map dg := by
        have := simS_split (A ++ e.s1 :: B) P (e.s1 :: (B ++ [0])) y0 (by
          have h2 : (0 : Fin 2) :: (A ++ e.s1 :: B) ++ [0] = ((0 : Fin 2) :: A) ++ e.s1 :: (B ++ [0]) := by simp
          rw [h2, hPy]; simp)
        rw [hPl] at this; simpa using this
      have hsp : ∀ V : List Sym, dg 0 :: (A.map dg ++ md a :: V) = P.map dg ++ dg y0 :: md a :: V := by
        intro V
        have := congrArg (List.map dg) hPy
        simp only [List.map_cons, List.map_append, List.map_nil] at this
        rw [← List.cons_append, this]; simp
      have := sim_gen ℓ hℓ es hlen cur (clsW a) e hE hd1 hok _ _ _
        (P.map dg ++ md y0 :: dg e.s1 :: (B ++ [0]).map dg ++ W) (md a) (md_gop a) hSp hfind
        (by
          intro Lsrc T sb hT
          have g := good_list T hT P
          have w := write_L' (wrOf (clsW a) e.s1) a y0 Lsrc [dg 1, dg e.s1, dg e.s2, dg e.dir]
            (T ++ sH :: P.map dg) (dg c :: C.map dg ++ W) sb (by simp)
            (fun u hu => (g u hu).1) (fun u hu => (g u hu).2) (fields_bk _ _ _ _)
          rw [hdr, wv_mid] at w
          rw [hdr]
          refine LReach.cast w rfl ?_ rfl ?_
          · simp only [List.append_assoc, List.cons_append]; rw [hsp]
          · have h3 := congrArg (· ++ W) (congrArg (List.map dg) hcC)
            simp at h3 ⊢; exact h3.symm)
      refine LReach.cast this rfl rfl rfl ?_
      simp [hdr, hs1]
    · -- move right
      have hs1 : simS (A.length + 2) (A ++ e.s1 :: B) = dg 0 :: A.map dg ++ dg e.s1 :: md c :: C.map dg := by
        have := simS_split (A ++ e.s1 :: B) (0 :: A ++ [e.s1]) C c (by simp [← hcC])
        simpa using this
      have := sim_gen ℓ hℓ es hlen cur (clsW a) e hE hd1 hok _ _ _
        (dg 0 :: A.map dg ++ dg e.s1 :: md c :: C.map dg ++ W) (md a) (md_gop a) hSp hfind
        (by
          intro Lsrc T sb hT
          have g := good_list T hT (0 :: A)
          have w := write_R (wrOf (clsW a) e.s1) a c Lsrc [dg 1, dg e.s1, dg e.s2, dg e.dir]
            (T ++ sH :: (0 :: A).map dg) (C.map dg ++ W) sb
            (fun u hu => (g u hu).1) (fun u hu => (g u hu).2) (fields_bk _ _ _ _)
          rw [wv_mid, hdr] at w
          rw [hdr]
          refine LReach.cast w rfl ?_ rfl ?_
          · simp
          · simp)
      refine LReach.cast this rfl rfl rfl ?_
      have : (e.dir = 0) = False := by rw [hdr]; decide
      simp [this, hs1]
  · simp at hstep

end DLBAParity.HwDec6.Loop
