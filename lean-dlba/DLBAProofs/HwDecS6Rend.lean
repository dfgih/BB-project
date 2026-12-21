import DLBAProofs.HwDecS6Tr

/-!
# S6U simStep, part 15: the right-end step, and the full simulated step (dispatch on the head).
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6

theorem wv_rend : wv (wrOf 3 1) 0 = 0 := by decide

/-- **One simulated step, head on the right end cell** (the SIM region is followed by `#`). -/
theorem sim_rend {n : Nat} (ℓ : Sym) (hℓ : ℓ = sL ∨ ℓ = sLm) (es : List (Ent n))
    (hlen : es.length = 4 * n) (cur : Fin n) (t : List (Fin 2))
    (c' : Config n) (hstep : step (decode (code es hlen)) ⟨cur, t.length + 1, t⟩ = some c')
    (W : List Sym) :
    LReach prog ⟨GOL, [], hd ℓ n ++ tblA es 0 (4 * cur.val) es.length 0 ++ sH ::
        (simS (t.length + 1) t ++ sH :: W)⟩
      ⟨PAY1, [], hd ℓ n ++ tblA es 0 (4 * c'.state.val) es.length 0 ++ sH :: (simS c'.head c'.tape ++ sH :: W)⟩ := by
  rw [step_rend] at hstep
  have e0 : code es hlen cur 3 = es[4 * cur.val + (3 : Fin 4).val]'(by have := cur.isLt; omega) := rfl
  rw [e0] at hstep
  generalize hE : es[4 * cur.val + (3 : Fin 4).val]'(by have := cur.isLt; omega) = e at hstep
  split at hstep
  · rename_i hok
    obtain ⟨hd1, hok⟩ := hok
    cases hstep
    have hfs : e.s1 = 1 ∧ e.s2 = 1 ∧ e.dir = 0 := by
      revert hok; rcases fin2 e.s1 with h1 | h1 <;> rcases fin2 e.s2 with h2 | h2 <;>
        rcases fin2 e.dir with h3 | h3 <;> simp [h1, h2, h3, okb] <;> decide
    obtain ⟨hs1, hs2, hdr⟩ := hfs
    have hs0 : simS (t.length + 1) t = dg 0 :: t.map dg ++ [md 0] := by
      have := simS_split t (0 :: t) [] 0 (by simp)
      simpa using this
    rw [hs0]
    have hfind : ∀ X, LReach prog ⟨sc, X ++ [sH], dg 0 :: t.map dg ++ [md 0] ++ sH :: W⟩
        ⟨GOPf 3, X ++ (sH :: dg 0 :: t.map dg), md 0 :: (sH :: W)⟩ := by
      intro X
      have := find_rend (X ++ [sH]) t W
      exact LReach.cast this (by simp) (by simp) (by simp) (by simp)
    have hSp : ∀ x ∈ sH :: dg 0 :: t.map dg, gopOK x = true := by
      have := dgs_gop (0 :: t); simpa using this
    obtain ⟨P, y0, hPy⟩ := last_split t
    have hPl : P.length = t.length := by
      have := congrArg List.length hPy; simp at this; omega
    have hsT : simS t.length t = P.map dg ++ [md y0, dg 0] := by
      have := simS_split t P [0] y0 (by rw [hPy]; simp)
      rw [hPl] at this; simpa using this
    have hsp : ∀ V : List Sym, dg 0 :: (t.map dg ++ md 0 :: V) = P.map dg ++ dg y0 :: md 0 :: V := by
      intro V
      have := congrArg (List.map dg) hPy
      simp only [List.map_cons, List.map_append, List.map_nil] at this
      rw [← List.cons_append, this]; simp
    have := sim_gen ℓ hℓ es hlen cur 3 e hE hd1 hok _ _ _
      (P.map dg ++ md y0 :: dg 0 :: sH :: W) (md 0) (md_gop 0) hSp hfind
      (by
        intro Lsrc T sb hT
        have g := good_list T hT P
        have w := write_L' (wrOf 3 e.s1) 0 y0 Lsrc [dg 1, dg e.s1, dg e.s2, dg e.dir]
          (T ++ sH :: P.map dg) (sH :: W) sb (by simp)
          (fun u hu => (g u hu).1) (fun u hu => (g u hu).2) (fields_bk _ _ _ _)
        rw [hs1, wv_rend, hdr] at w
        rw [hs1, hdr]
        refine LReach.cast w rfl ?_ rfl ?_
        · simp only [List.append_assoc, List.cons_append]; rw [hsp]
        · simp)
    refine LReach.cast this rfl rfl rfl ?_
    simp [hsT]
  · simp at hstep

/-- **One simulated step, any head position.** The SIM region is followed by `#`. -/
theorem sim_step {n : Nat} (ℓ : Sym) (hℓ : ℓ = sL ∨ ℓ = sLm) (es : List (Ent n))
    (hlen : es.length = 4 * n) (c c' : Config n) (ht : c.tape.length = n)
    (hh : c.head ≤ c.tape.length + 1)
    (hstep : step (decode (code es hlen)) c = some c') (W : List Sym) :
    LReach prog ⟨GOL, [], hd ℓ n ++ tblA es 0 (4 * c.state.val) es.length 0 ++ sH ::
        (simS c.head c.tape ++ sH :: W)⟩
      ⟨PAY1, [], hd ℓ n ++ tblA es 0 (4 * c'.state.val) es.length 0 ++ sH :: (simS c'.head c'.tape ++ sH :: W)⟩ := by
  rcases c with ⟨cur, h, t⟩
  simp only at ht hh ⊢
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · exact LReach.cast (sim_lend ℓ hℓ es hlen cur t ht c' hstep (sH :: W)) rfl (by simp) rfl (by simp)
  · by_cases hr : h = t.length + 1
    · subst hr; exact sim_rend ℓ hℓ es hlen cur t c' hstep W
    · have hlt : h - 1 < t.length := by omega
      have ht' : t = t.take (h - 1) ++ t[h - 1] :: t.drop (h - 1 + 1) := by
        simp
      have hA : (t.take (h - 1)).length + 1 = h := by simp; omega
      have := sim_mid ℓ hℓ es hlen cur (t.take (h - 1)) (t.drop (h - 1 + 1)) (t[h - 1]) c'
        (by rw [hA, ← ht']; exact hstep) (sH :: W)
      rw [hA, ← ht'] at this
      exact this

end DLBAParity.HwDec6.Loop

/-!
# S6U simStep, part 16: the halting step (undefined or invalid entry) — the run reaches `VERD` on the
end marker `E`/`Em` with the whole region intact (src mark on the read entry).
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6

/-- Read half up to the field reader. -/
theorem read_pre {n : Nat} (ℓ : Sym) (hℓ : ℓ = sL ∨ ℓ = sLm) (es : List (Ent n)) (P : Nat)
    (hP : P + 4 ≤ es.length) (r : Fin 4) (SIM Spre Spost : List Sym) (y : Sym) (hy : gopOK y = true)
    (hS : ∀ x ∈ Spre, gopOK x = true)
    (hfind : ∀ X, LReach prog ⟨sc, X ++ [sH], SIM⟩ ⟨GOPf r, X ++ Spre, y :: Spost⟩) :
    LReach prog ⟨GOL, [], hd ℓ n ++ tblA es 0 P es.length 0 ++ sH :: SIM⟩
      ⟨RDf r, hd ℓ n ++ tblA (es.take (P + r.val)) 0 P (P + r.val) 0 ++ [barS (P + r.val == P) true],
       edig (es[P + r.val]'(by have := r.isLt; omega)) ++
         tblA (es.drop (P + r.val + 1)) (P + r.val + 1) P (P + r.val) 0 ++ Spre ++ y :: Spost⟩ := by
  have hpl1 := tblA_plain P es.length (es.take P) 0 (Or.inr (by simp; omega)) (Or.inr (by simp; omega))
  have hpl2 := tblA_plain P es.length (es.drop (P + 4)) (P + 4) (Or.inl (by omega)) (Or.inr (by simp; omega))
  have a1 := to_RD ℓ hℓ r _ _ hpl1 hpl2 (es[P]'(by omega)) (es[P + 1]'(by omega)) (es[P + 2]'(by omega))
    (es[P + 3]'(by omega)) SIM Spre Spost y hy hS hfind
  obtain ⟨e1, e2⟩ := skp_eq es P hP r
  rw [tbl_blk es P hP]
  refine LReach.cast a1 (by simp) (by simp) ?_ ?_
  · simp only [List.append_assoc]; rw [e1]
  · have := congrArg (· ++ Spre ++ y :: Spost) e2
    simp only [List.append_assoc] at this ⊢
    rw [this, edigM_zero]

def notE (x : Sym) : Bool := x.val < 10 || x.val == 12 || x.val == 13
theorem VERD_walk : ∀ x, notE x = true → prog.δL VERD x = .go VERD x .R := by decide
theorem plain_notE : ∀ x, isPlain x = true → notE x = true := by decide
theorem bar_notE (a b : Bool) : notE (barS a b) = true := by cases a <;> cases b <;> rfl

theorem tblA_notE {n : Nat} (es : List (Ent n)) (k P S : Nat) : ∀ x ∈ tblA es k P S 0, notE x = true :=
  tblA_pred P S 0 notE es k rfl (by decide) (fun j _ _ => bar_notE _ _)

theorem oh_notE (n q : Nat) : ∀ x ∈ oh n q, notE x = true := fun x h => plain_notE x (oh_plain n q x h)
theorem dg_notE : ∀ b : Fin 2, notE (dg b) = true := by decide

/-- **The halting step**, generic in the head class. -/
theorem halt_gen {n : Nat} (ℓ : Sym) (hℓ : ℓ = sL ∨ ℓ = sLm) (es : List (Ent n))
    (hlen : es.length = 4 * n) (cur : Fin n) (r : Fin 4) (e : Ent n)
    (hE : es[4 * cur.val + r.val]'(by have := cur.isLt; have := r.isLt; omega) = e)
    (hbad : ¬ (e.d = 1 ∧ okb r e.s1 e.s2 e.dir = true))
    (SIM Z Spre Spost : List Sym) (ε y : Sym) (hy : gopOK y = true) (hS : ∀ x ∈ Spre, gopOK x = true)
    (hfind : ∀ X, LReach prog ⟨sc, X ++ [sH], SIM ++ ε :: Z⟩ ⟨GOPf r, X ++ Spre, y :: Spost⟩)
    (hcons : Spre ++ y :: Spost = sH :: (SIM ++ ε :: Z)) (hSIM : ∀ x ∈ SIM, notE x = true) :
    LReach prog ⟨GOL, [], hd ℓ n ++ tblA es 0 (4 * cur.val) es.length 0 ++ sH :: (SIM ++ ε :: Z)⟩
      ⟨VERD, hd ℓ n ++ tblA es 0 (4 * cur.val) (4 * cur.val + r.val) 0 ++ sH :: SIM, ε :: Z⟩ := by
  have hP : 4 * cur.val + 4 ≤ es.length := by have := cur.isLt; omega
  have hSl : 4 * cur.val + r.val < es.length := by have := r.isLt; omega
  have a1 := read_pre ℓ hℓ es (4 * cur.val) hP r (SIM ++ ε :: Z) Spre Spost y hy hS hfind
  simp only [hE, List.append_assoc, hcons] at a1
  generalize hL : hd ℓ n ++ (tblA (es.take (4 * cur.val + r.val)) 0 (4 * cur.val) (4 * cur.val + r.val) 0 ++
    [barS (4 * cur.val + r.val == 4 * cur.val) true]) = L at a1
  generalize hTQ : tblA (es.drop (4 * cur.val + r.val + 1)) (4 * cur.val + r.val + 1) (4 * cur.val)
    (4 * cur.val + r.val) 0 = TQ at a1
  have hTQ' : ∀ x ∈ TQ, notE x = true := by rw [← hTQ]; exact tblA_notE _ _ _ _
  have hfin : L ++ edig e ++ TQ ++ sH :: SIM =
      hd ℓ n ++ tblA es 0 (4 * cur.val) (4 * cur.val + r.val) 0 ++ sH :: SIM := by
    rw [tblA_split (4 * cur.val) (4 * cur.val + r.val) 0 es (4 * cur.val + r.val) hSl, ← hL, ← hTQ, hE]
    simp [entM, edigM_zero]
  have hw : ∀ pre post : List Sym, pre ++ post = edig e →
      LReach prog ⟨VERD, L ++ pre, post ++ (TQ ++ sH :: (SIM ++ ε :: Z))⟩
        ⟨VERD, hd ℓ n ++ tblA es 0 (4 * cur.val) (4 * cur.val + r.val) 0 ++ sH :: SIM, ε :: Z⟩ := by
    intro pre post hpp
    have w := walkRb VERD_walk (post ++ TQ ++ sH :: SIM) (L ++ pre) (ε :: Z) (by
      intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with (h | h) | h | h
      · have : x ∈ edig e := by rw [← hpp]; exact List.mem_append_right _ h
        exact plain_notE x (edig_plain e x this)
      · exact hTQ' x h
      · subst h; rfl
      · exact hSIM x h)
    refine LReach.cast w rfl (by simp) ?_ rfl
    rw [← hfin, ← hpp]; simp
  rcases fin2 e.d with hd0 | hd0
  · have a2 := read_none r L (dg e.s1 :: dg e.s2 :: dg e.dir :: oh n e.q.val ++ (TQ ++ sH :: (SIM ++ ε :: Z)))
    refine LReach.cast (a1.trans (LReach.cast a2 rfl (by simp [edig, hd0]) rfl rfl |>.trans (hw [dg 0] _ ?_)))
      rfl (by simp) rfl rfl
    simp [edig, hd0]
  · have hok : okb r e.s1 e.s2 e.dir = false := by
      cases h : okb r e.s1 e.s2 e.dir
      · rfl
      · exact absurd ⟨hd0, h⟩ hbad
    have a2 := read_fields r e.s1 e.s2 e.dir L (oh n e.q.val ++ (TQ ++ sH :: (SIM ++ ε :: Z)))
    simp only [hok] at a2
    refine LReach.cast (a1.trans (LReach.cast a2 rfl (by simp [edig, hd0]) rfl rfl |>.trans (hw _ _ ?_)))
      rfl (by simp) rfl rfl
    simp [edig, hd0]

end DLBAParity.HwDec6.Loop

/-!
# S6U simStep, part 17: the halting step for any head position.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6

theorem md_notE : ∀ b : Fin 2, notE (md b) = true := by decide

theorem simS_notE (h : Nat) (t : List (Fin 2)) : ∀ x ∈ simS h t, notE x = true := by
  intro x hx
  simp only [simS, List.mem_append, List.mem_cons, List.mem_map] at hx
  rcases hx with ⟨b, _, rfl⟩ | rfl | ⟨b, _, rfl⟩
  · exact dg_notE b
  · exact md_notE _
  · exact dg_notE b

theorem sim_notE (h : Nat) (t : List (Fin 2)) (W : List Sym) (hW : ∀ x ∈ W, notE x = true) :
    ∀ x ∈ simS h t ++ sH :: W, notE x = true := by
  intro x hx
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with h | rfl | h
  · exact simS_notE _ _ x h
  · rfl
  · exact hW x h

/-- **The halting step, any head position**: the run reaches `VERD` on the end marker with the region
intact except the src mark on the read entry `4·state + r`. -/
theorem halt_step {n : Nat} (ℓ : Sym) (hℓ : ℓ = sL ∨ ℓ = sLm) (es : List (Ent n))
    (hlen : es.length = 4 * n) (c : Config n) (hh : c.head ≤ c.tape.length + 1)
    (hstep : step (decode (code es hlen)) c = none) (W Z : List Sym) (ε : Sym)
    (hW : ∀ x ∈ W, notE x = true) :
    ∃ r : Fin 4, LReach prog
      ⟨GOL, [], hd ℓ n ++ tblA es 0 (4 * c.state.val) es.length 0 ++ sH ::
        (simS c.head c.tape ++ sH :: W ++ ε :: Z)⟩
      ⟨VERD, hd ℓ n ++ tblA es 0 (4 * c.state.val) (4 * c.state.val + r.val) 0 ++ sH ::
        (simS c.head c.tape ++ sH :: W), ε :: Z⟩ := by
  rcases c with ⟨cur, h, t⟩
  simp only at hh ⊢
  have hN := sim_notE h t W hW
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · refine ⟨0, ?_⟩
    rw [step_lend] at hstep
    have hbad : ¬ ((code es hlen cur 0).d = 1 ∧ okb 0 (code es hlen cur 0).s1 (code es hlen cur 0).s2
        (code es hlen cur 0).dir = true) := by
      intro hc; rw [if_pos hc] at hstep; cases hstep
    rw [simS_zero] at hN ⊢
    exact halt_gen ℓ hℓ es hlen cur 0 _ rfl hbad _ Z [] _ ε sH (by decide) (by simp)
      (fun X => LReach.cast (find_lend X _) rfl rfl (List.append_nil X).symm rfl) (by simp) hN
  · by_cases hr : h = t.length + 1
    · subst hr
      refine ⟨3, ?_⟩
      rw [step_rend] at hstep
      have hbad : ¬ ((code es hlen cur 3).d = 1 ∧ okb 3 (code es hlen cur 3).s1 (code es hlen cur 3).s2
          (code es hlen cur 3).dir = true) := by
        intro hc; rw [if_pos hc] at hstep; cases hstep
      have hs0 : simS (t.length + 1) t = dg 0 :: t.map dg ++ [md 0] := by
        have := simS_split t (0 :: t) [] 0 (by simp)
        simpa using this
      rw [hs0] at hN ⊢
      exact halt_gen ℓ hℓ es hlen cur 3 _ rfl hbad _ Z (sH :: dg 0 :: t.map dg) (sH :: W ++ ε :: Z) ε (md 0)
        (md_gop 0) (by have := dgs_gop (0 :: t); simpa using this)
        (fun X => LReach.cast (find_rend (X ++ [sH]) t (W ++ ε :: Z)) (by simp) (by simp) (by simp) rfl)
        (by simp) hN
    · have hlt : h - 1 < t.length := by omega
      have ht' : t = t.take (h - 1) ++ t[h - 1] :: t.drop (h - 1 + 1) := by simp
      have hA : (t.take (h - 1)).length + 1 = h := by simp; omega
      generalize hAd : t.take (h - 1) = A at ht' hA
      generalize hBd : t.drop (h - 1 + 1) = B at ht'
      generalize had : t[h - 1] = a at ht'
      subst ht' hA
      refine ⟨clsW a, ?_⟩
      rw [step_mid] at hstep
      have hbad : ¬ ((code es hlen cur (clsW a)).d = 1 ∧ okb (clsW a) (code es hlen cur (clsW a)).s1
          (code es hlen cur (clsW a)).s2 (code es hlen cur (clsW a)).dir = true) := by
        intro hc; rw [if_pos hc] at hstep; cases hstep
      obtain ⟨c, C, hcC⟩ : ∃ c C, B ++ [(0 : Fin 2)] = c :: C := by
        cases B with
        | nil => exact ⟨0, [], rfl⟩
        | cons b B' => exact ⟨b, B' ++ [0], rfl⟩
      have hs0 : simS (A.length + 1) (A ++ a :: B) = dg 0 :: A.map dg ++ md a :: dg c :: C.map dg := by
        have := simS_split (A ++ a :: B) (0 :: A) (c :: C) a (by simp [← hcC])
        simpa using this
      rw [hs0] at hN ⊢
      exact halt_gen ℓ hℓ es hlen cur (clsW a) _ rfl hbad _ Z (sH :: dg 0 :: A.map dg)
        (dg c :: C.map dg ++ sH :: W ++ ε :: Z) ε (md a)
        (md_gop a) (by have := dgs_gop (0 :: A); simpa using this)
        (fun X => by
          have := find_mid (X ++ [sH]) A a c (C.map dg ++ sH :: W ++ ε :: Z)
          rw [gopW_eq] at this
          exact LReach.cast this (by simp) (by simp) (by simp) (by simp))
        (by simp) hN

end DLBAParity.HwDec6.Loop

/-!
# S6U pay, modes B and C (logical part): decrement of Q, and the underflow transitions.
Q is stored MSB first, i.e. `(encL k v).reverse`, its LSB next to the end marker.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4

def qreg (k v : Nat) : List Sym := ((encL k v).reverse).map dg

def decF (w : Sym) : Sym := if w = sD0 then sD1 else w

theorem PAY1_Lm : prog.δL PAY1 sLm = .go PAY2 sLm .R := by decide
theorem PAY2_walk : ∀ x, notE x = true → prog.δL PAY2 x = .go PAY2 x .R := by decide
theorem PAY2_E : prog.δL PAY2 sE = .go DECB sE .L := by decide
theorem PAY2_Em : prog.δL PAY2 sEm = .go DECC sEm .L := by decide
theorem DEC_0 : ∀ s, s = DECB ∨ s = DECC → prog.δL s sD0 = .go s (decF sD0) .L := by
  intro s hs; rcases hs with rfl | rfl <;> decide
theorem DEC_1 : ∀ s, s = DECB ∨ s = DECC → prog.δL s sD1 = .go GOL sD0 .L := by
  intro s hs; rcases hs with rfl | rfl <;> decide
theorem GOL_walk : ∀ x, notL x = true → prog.δL GOL x = .go GOL x .L := by decide
theorem DECB_H : prog.δL DECB sH = .go UFB sH .R := by decide
theorem DECC_H : prog.δL DECC sH = .go UFC sH .R := by decide
theorem UF_walk : ∀ s, s = UFB ∨ s = UFC → ∀ x, notE x = true → prog.δL s x = .go s x .R := by
  intro s hs; rcases hs with rfl | rfl <;> decide
theorem UFB_E : prog.δL UFB sE = .go GOL sEm .L := by decide
theorem UFC_Em : prog.δL UFC sEm = .go RQ sE .L := by decide
theorem dg0 : dg 0 = sD0 := rfl
theorem dg1 : dg 1 = sD1 := rfl
theorem dg_notL : ∀ b : Fin 2, notL (dg b) = true := by decide

theorem dgs_notL (L : List (Fin 2)) : ∀ x ∈ L.map dg, notL x = true := by
  intro x hx; simp only [List.mem_map] at hx; obtain ⟨b, _, rfl⟩ := hx; exact dg_notL b
theorem dgs_notE (L : List (Fin 2)) : ∀ x ∈ L.map dg, notE x = true := by
  intro x hx; simp only [List.mem_map] at hx; obtain ⟨b, _, rfl⟩ := hx; exact dg_notE b

/-- **Pay one unit in mode B/C** (Q = v + 1 > 0): back at the loop head with Q = v. -/
theorem pay_dec (s : Fin p) (ε : Sym) (hs : (s = DECB ∧ ε = sE) ∨ (s = DECC ∧ ε = sEm))
    (Y Z : List Sym) (hYL : ∀ y ∈ Y, notL y = true) (hYE : ∀ y ∈ Y, notE y = true)
    (k v : Nat) (hv : v + 1 < 2 ^ k) :
    LReach prog ⟨PAY1, [], sLm :: Y ++ qreg k (v + 1) ++ ε :: Z⟩
      ⟨GOL, [], sLm :: Y ++ qreg k v ++ ε :: Z⟩ := by
  obtain ⟨p, t, h1, h2⟩ := encL_dec k v hv
  have hs' : s = DECB ∨ s = DECC := by rcases hs with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hq1 : qreg k (v + 1) = p.reverse.map dg ++ dg 1 :: List.replicate t sD0 := by
    simp [qreg, h1, List.map_replicate]; exact Or.inr rfl
  have hq0 : qreg k v = p.reverse.map dg ++ dg 0 :: List.replicate t sD1 := by
    simp [qreg, h2, List.map_replicate]; exact Or.inr rfl
  rw [hq1, hq0]
  have a1 := LReach.of_step (lstepR (P := prog) (ls := []) (rs := Y ++ (p.reverse.map dg ++ dg 1 ::
    List.replicate t sD0) ++ ε :: Z) PAY1_Lm)
  have a2 := walkRb PAY2_walk (Y ++ (p.reverse.map dg ++ dg 1 :: List.replicate t sD0)) [sLm] (ε :: Z) (by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hx
    rcases hx with h | h | h | ⟨_, h⟩
    · exact hYE x h
    · exact dgs_notE _ x h
    · subst h; decide
    · subst h; decide)
  have hE : prog.δL PAY2 ε = .go s ε .L := by
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact PAY2_E
    · exact PAY2_Em
  have a3 := stepWalkL (f := decF) hE ([sLm] ++ Y ++ p.reverse.map dg) (List.replicate t sD0) (dg 1) Z (by
    intro w hw; simp only [List.mem_replicate] at hw; rw [hw.2]; exact DEC_0 s hs')
  have a4 := toL (DEC_1 s hs') GOL_walk sLm (Y ++ p.reverse.map dg)
    ((List.replicate t sD0).map decF ++ ε :: Z) (by
      intro y hy; simp only [List.mem_append] at hy
      rcases hy with h | h
      · exact hYL y h
      · exact dgs_notL _ y h)
  have hm : (List.replicate t sD0).map decF = List.replicate t sD1 := by
    simp [List.map_replicate, decF]
  rw [hm] at a4
  refine LReach.cast (a1.trans ((LReach.cast a2 rfl (by simp) rfl rfl).trans
    (LReach.cast a3 (by simp) rfl rfl rfl |>.trans (LReach.cast a4 ?_ ?_ rfl rfl))))
    rfl (by simp) rfl (by simp [dg0])
  · simp
  · simp; exact ⟨rfl, Or.inr rfl⟩

theorem qreg_zero (k : Nat) : qreg k 0 = List.replicate k sD0 := by
  simp [qreg, encL_zero, List.map_replicate]; exact Or.inr rfl
theorem qreg_max (k : Nat) : qreg k (2 ^ k - 1) = List.replicate k sD1 := by
  simp [qreg, encL_max, List.map_replicate]; exact Or.inr rfl

/-- Common part of the underflows: from `PAY1` to `UF·` on the end marker, Q = 0 turned into all ones. -/
theorem pay_uf_pre (s u : Fin p) (ε : Sym)
    (hs : (s = DECB ∧ u = UFB ∧ ε = sE) ∨ (s = DECC ∧ u = UFC ∧ ε = sEm))
    (Y0 Z : List Sym) (hYE : ∀ y ∈ Y0, notE y = true) (k : Nat) :
    LReach prog ⟨PAY1, [], sLm :: Y0 ++ sH :: qreg k 0 ++ ε :: Z⟩
      ⟨u, sLm :: Y0 ++ sH :: List.replicate k sD1, ε :: Z⟩ := by
  rw [qreg_zero]
  have hs' : s = DECB ∨ s = DECC := by rcases hs with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have a1 := LReach.of_step (lstepR (P := prog) (ls := []) (rs := Y0 ++ sH :: List.replicate k sD0 ++ ε :: Z)
    PAY1_Lm)
  have a2 := walkRb PAY2_walk (Y0 ++ sH :: List.replicate k sD0) [sLm] (ε :: Z) (by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hx
    rcases hx with h | h | ⟨_, h⟩
    · exact hYE x h
    · subst h; decide
    · subst h; decide)
  have hE : prog.δL PAY2 ε = .go s ε .L := by
    rcases hs with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
    · exact PAY2_E
    · exact PAY2_Em
  have a3 := stepWalkL (f := decF) hE ([sLm] ++ Y0) (List.replicate k sD0) sH Z (by
    intro w hw; simp only [List.mem_replicate] at hw; rw [hw.2]; exact DEC_0 s hs')
  have hm : (List.replicate k sD0).map decF = List.replicate k sD1 := by
    simp [List.map_replicate, decF]
  rw [hm] at a3
  have hH : prog.δL s sH = .go u sH .R := by
    rcases hs with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · exact DECB_H
    · exact DECC_H
  have hu : u = UFB ∨ u = UFC := by rcases hs with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> simp [h]
  have a4 := LReach.of_step (lstepR (P := prog) (ls := [sLm] ++ Y0) (rs := List.replicate k sD1 ++ ε :: Z) hH)
  have a5 := walkRb (UF_walk u hu) (List.replicate k sD1) ([sLm] ++ Y0 ++ [sH]) (ε :: Z) (by
    intro x hx; simp only [List.mem_replicate] at hx; rw [hx.2]; decide)
  exact LReach.cast (a1.trans ((LReach.cast a2 rfl (by simp) rfl rfl).trans
    ((LReach.cast a3 (by simp) rfl rfl rfl).trans (a4.trans a5)))) rfl (by simp) (by simp) rfl

/-- **Underflow in mode B**: Q = 0 becomes all ones, the end marker becomes `Em` (mode C). -/
theorem pay_ufB (Y0 Z : List Sym) (hYL : ∀ y ∈ Y0, notL y = true) (hYE : ∀ y ∈ Y0, notE y = true)
    (k : Nat) :
    LReach prog ⟨PAY1, [], sLm :: Y0 ++ sH :: qreg k 0 ++ sE :: Z⟩
      ⟨GOL, [], sLm :: Y0 ++ sH :: qreg k (2 ^ k - 1) ++ sEm :: Z⟩ := by
  have a := pay_uf_pre DECB UFB sE (Or.inl ⟨rfl, rfl, rfl⟩) Y0 Z hYE k
  have b := toL UFB_E GOL_walk sLm (Y0 ++ sH :: List.replicate k sD1) Z (by
    intro y hy; simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hy
    rcases hy with h | h | ⟨_, h⟩
    · exact hYL y h
    · subst h; decide
    · subst h; decide)
  rw [qreg_max]
  exact LReach.cast (a.trans (LReach.cast b (by simp) rfl rfl rfl)) rfl rfl rfl (by simp)

/-- **Underflow in mode C**: pass (go reset Q), the end marker back to `E`. -/
theorem pay_ufC (Y0 Z : List Sym) (hYE : ∀ y ∈ Y0, notE y = true) (k : Nat) :
    LReach prog ⟨PAY1, [], sLm :: Y0 ++ sH :: qreg (k + 1) 0 ++ sEm :: Z⟩
      ⟨RQ, sLm :: Y0 ++ sH :: List.replicate k sD1, sD1 :: sE :: Z⟩ := by
  have a := pay_uf_pre DECC UFC sEm (Or.inr ⟨rfl, rfl, rfl⟩) Y0 Z hYE (k + 1)
  have b := LReach.of_step (lstepL (P := prog) (ls := sLm :: Y0 ++ sH :: List.replicate k sD1) (x := sD1)
    (rs := Z) UFC_Em)
  rw [List.replicate_succ'] at a
  exact a.trans (LReach.cast b (by simp) rfl rfl rfl)

end DLBAParity.HwDec6.Loop

/-!
# S6U reset after a pass: Q := 0, SIM := blank with the head on cell 1, all table marks cleared,
ptr on entry 0; ends in the odometer `OD4`.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4

def clr (x : Sym) : Sym := if 5 ≤ x.val ∧ x.val ≤ 7 then sB else x
def toZ (_ : Sym) : Sym := sD0

theorem RQ_dg : ∀ b : Fin 2, prog.δL RQ (dg b) = .go RQ (toZ (dg b)) .L := by decide
theorem RQ_dg' : ∀ b : Fin 2, prog.δL RQ (dg b) = .go RQ sD0 .L := by decide
theorem RQ_H : prog.δL RQ sH = .go RP sH .L := by decide
theorem RP_dg : ∀ b : Fin 2, prog.δL RP (dg b) = .go RP (id (dg b)) .L := by decide
theorem RP_H : prog.δL RP sH = .go RSIM sH .L := by decide
theorem RSIM_dg : ∀ b : Fin 2, prog.δL RSIM (dg b) = .go RSIM (toZ (dg b)) .L := by decide
theorem RSIM_md : ∀ b : Fin 2, prog.δL RSIM (md b) = .go RSIM (toZ (md b)) .L := by decide
theorem RSIM_H : prog.δL RSIM sH = .go RS1 sH .R := by decide
theorem RS1_0 : prog.δL RS1 sD0 = .go RS2 sD0 .R := by decide
theorem RS2_0 : prog.δL RS2 sD0 = .go RS3 sM0 .L := by decide
theorem RS3_0 : prog.δL RS3 sD0 = .go RS3 sD0 .L := by decide
theorem RS3_H : prog.δL RS3 sH = .go RT sH .L := by decide
theorem RT_dg : ∀ b : Fin 2, prog.δL RT (dg b) = .go RT (clr (dg b)) .L := by decide
theorem RT_bar : ∀ a b : Bool, prog.δL RT (barS a b) = .go RT (clr (barS a b)) .L := by decide
theorem RT_H : prog.δL RT sH = .go RT2 sH .R := by decide
theorem RT2_B : prog.δL RT2 sB = .go OD4 sBP .R := by decide

theorem tblA_clr {n : Nat} (M : Nat) (P S : Nat) :
    ∀ (es : List (Ent n)) (k : Nat), k + es.length ≤ M →
      (tblA es k P S 0).map clr = tblA es k M M 0
  | [], _, _ => by simp [tblA]
  | e :: es, k, h => by
    simp only [tblA, List.map_append, ite_self, entM, edigM_zero, List.map_cons]
    have hk : (k == M) = false := by simp at h ⊢; omega
    rw [hk, tblA_clr M P S es (k + 1) (by simp at h; omega)]
    have h1 : clr (barS (k == P) (k == S)) = barS false false := by
      cases (k == P) <;> cases (k == S) <;> decide
    have h2 : (edig e).map clr = edig e := by
      have hc : ∀ x ∈ edig e, clr x = id x := by
        intro x hx
        have := edig_plain e x hx
        simp only [clr, isPlain, id] at this ⊢
        split
        · simp at this; omega
        · rfl
      exact (List.map_congr_left hc).trans (List.map_id _)
    rw [h1, h2]

theorem sM0_bar : ∀ a b : Bool, sM0 ≠ barS a b := by decide

theorem tblA_mem0 {n : Nat} (P S : Nat) (es : List (Ent n)) (k : Nat) :
    ∀ x ∈ tblA es k P S 0, (∃ b : Fin 2, x = dg b) ∨ ∃ a b : Bool, x = barS a b := by
  intro x hx
  rcases tblA_mem P S 0 es k x hx with h | h | ⟨j, _, _, h⟩
  · -- marked digits cannot occur with c = 0
    exfalso
    induction es generalizing k with
    | nil => simp [tblA] at hx
    | cons e es ih =>
      simp only [tblA, ite_self, entM, edigM_zero, List.mem_append, List.mem_cons] at hx
      rcases hx with (h' | h') | h'
      · subst h; exact sM0_bar _ _ h'
      · subst h; have := edig_plain e _ h'; simp [isPlain] at this
      · exact ih (k + 1) h'
  · exact Or.inl h
  · exact Or.inr ⟨_, _, h⟩

/-- **Reset**, from `RQ` on the last Q digit. -/
theorem reset_core {n : Nat} (ℓ : Sym) (es : List (Ent n)) (hne : 0 < es.length) (P S : Nat)
    (SIM : List Sym) (hSIM : ∀ x ∈ SIM, (∃ b : Fin 2, x = dg b) ∨ ∃ b : Fin 2, x = md b)
    (m : Nat) (hm : SIM.length = m + 2)
    (P0 Qi : List (Fin 2)) (q : Fin 2) (Z : List Sym) :
    LReach prog ⟨RQ, hd ℓ n ++ tblA es 0 P S 0 ++ sH :: (SIM ++ sH :: (P0.map dg ++ sH :: Qi.map dg)),
        dg q :: sE :: Z⟩
      ⟨OD4, hd ℓ n ++ [sBP], edig (es[0]'hne) ++ tblA (es.drop 1) 1 0 es.length 0 ++ sH ::
        (List.replicate 1 sD0 ++ sM0 :: List.replicate m sD0 ++ sH :: (P0.map dg ++ sH ::
          List.replicate (Qi.length + 1) sD0)) ++ sE :: Z⟩ := by
  -- Q
  have a1 := stepWalkL (f := toZ) (RQ_dg' q)
    (hd ℓ n ++ tblA es 0 P S 0 ++ sH :: (SIM ++ sH :: P0.map dg)) (Qi.map dg) sH (sE :: Z) (by
      intro w hw; simp only [List.mem_map] at hw; obtain ⟨b, _, rfl⟩ := hw; exact RQ_dg b)
  have hz : (Qi.map dg).map toZ ++ [sD0] = List.replicate (Qi.length + 1) sD0 := by
    have : (toZ ∘ dg) = fun _ => sD0 := rfl
    simp [this, List.replicate_succ', List.map_const']
  -- P0
  have a2 := stepWalkL (f := id) RQ_H (hd ℓ n ++ tblA es 0 P S 0 ++ sH :: SIM) (P0.map dg) sH
    ((Qi.map dg).map toZ ++ sD0 :: sE :: Z) (by
      intro w hw; simp only [List.mem_map] at hw; obtain ⟨b, _, rfl⟩ := hw; exact RP_dg b)
  -- SIM
  have a3 := stepWalkL (f := toZ) RP_H (hd ℓ n ++ tblA es 0 P S 0) SIM sH
    ((P0.map dg).map id ++ sH :: ((Qi.map dg).map toZ ++ sD0 :: sE :: Z)) (by
      intro w hw; rcases hSIM w hw with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact RSIM_dg b
      · exact RSIM_md b)
  have hS0 : SIM.map toZ = sD0 :: sD0 :: List.replicate m sD0 := by
    show SIM.map (fun _ => sD0) = _
    rw [List.map_const', hm]; rfl
  rw [hS0] at a3
  have a4 := LReach.of_step (lstepR (P := prog) (ls := hd ℓ n ++ tblA es 0 P S 0)
    (rs := sD0 :: sD0 :: List.replicate m sD0 ++ sH :: ((P0.map dg).map id ++ sH :: ((Qi.map dg).map toZ ++
      sD0 :: sE :: Z))) RSIM_H)
  have a5 := LReach.of_step (lstepR (P := prog) (ls := hd ℓ n ++ tblA es 0 P S 0 ++ [sH])
    (rs := sD0 :: List.replicate m sD0 ++ sH :: ((P0.map dg).map id ++ sH :: ((Qi.map dg).map toZ ++
      sD0 :: sE :: Z))) RS1_0)
  have a6 := LReach.of_step (lstepL (P := prog) (ls := hd ℓ n ++ tblA es 0 P S 0 ++ [sH]) (x := sD0)
    (rs := List.replicate m sD0 ++ sH :: ((P0.map dg).map id ++ sH :: ((Qi.map dg).map toZ ++
      sD0 :: sE :: Z))) RS2_0)
  have a7 := LReach.of_step (lstepL (P := prog) (ls := hd ℓ n ++ tblA es 0 P S 0) (x := sH)
    (rs := sM0 :: List.replicate m sD0 ++ sH :: ((P0.map dg).map id ++ sH :: ((Qi.map dg).map toZ ++
      sD0 :: sE :: Z))) RS3_0)
  -- TABLE
  have a8 := stepWalkL (f := clr) RS3_H (ℓ :: List.replicate n sD1) (tblA es 0 P S 0) sH
    (sD0 :: sM0 :: List.replicate m sD0 ++ sH :: ((P0.map dg).map id ++ sH :: ((Qi.map dg).map toZ ++
      sD0 :: sE :: Z))) (by
      intro w hw; rcases tblA_mem0 P S es 0 w hw with ⟨b, rfl⟩ | ⟨a, b, rfl⟩
      · exact RT_dg b
      · exact RT_bar a b)
  rw [tblA_clr es.length P S es 0 (by simp)] at a8
  have hsp : tblA es 0 es.length es.length 0 = sB :: edig (es[0]'hne) ++ tblA (es.drop 1) 1 es.length es.length 0 := by
    have := tblA_split es.length es.length 0 es 0 hne
    have h0 : (0 == es.length) = false := by simp; omega
    simp only [h0, beq_self_eq_true, ite_self, entM, edigM_zero, List.take_zero, tblA] at this
    simpa [barS_ff] using this
  have hsp2 : tblA (es.drop 1) 1 es.length es.length 0 = tblA (es.drop 1) 1 0 es.length 0 := by
    apply tblA_congr; intro j h1 h2; simp at h2
    refine ⟨?_, rfl, fun _ => rfl⟩
    have a : (j == es.length) = false := by simp; omega
    have b : (j == 0) = false := by simp; omega
    rw [a, b]
  rw [hsp, hsp2] at a8
  have a9 := LReach.of_step (lstepR (P := prog) (ls := ℓ :: List.replicate n sD1)
    (rs := sB :: edig (es[0]'hne) ++ tblA (es.drop 1) 1 0 es.length 0 ++ sH :: (sD0 :: sM0 ::
      List.replicate m sD0 ++ sH :: ((P0.map dg).map id ++ sH :: ((Qi.map dg).map toZ ++
      sD0 :: sE :: Z)))) RT_H)
  have a10 := LReach.of_step (lstepR (P := prog) (ls := ℓ :: List.replicate n sD1 ++ [sH])
    (rs := edig (es[0]'hne) ++ tblA (es.drop 1) 1 0 es.length 0 ++ sH :: (sD0 :: sM0 ::
      List.replicate m sD0 ++ sH :: ((P0.map dg).map id ++ sH :: ((Qi.map dg).map toZ ++
      sD0 :: sE :: Z)))) RT2_B)
  rw [← hz]
  simp only [hd, List.append_assoc, List.cons_append, List.map_id, List.singleton_append, List.nil_append,
    List.replicate_one] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ⊢
  exact a1.trans (a2.trans (a3.trans (a4.trans (a5.trans (a6.trans (a7.trans (a8.trans (a9.trans a10))))))))

end DLBAParity.HwDec6.Loop

/-!
# S6U pay in mode A (raw): tick of the unary remainder left of the region, and its exhaustion.
The raw part `A` left of the region has the shape `X ++ 0 :: 1^b`; a tick turns the first `1` into `0`.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4

abbrev CM := comp prog

theorem PAY1_L : prog.δL PAY1 sL = .exit rT1 sL := by decide
theorem T1_1 : CM.δ (ix (.raw rT1)) (.work 1) = some (ix (.raw rT2), .work 1, .L) := comp_raw prog (show prog.δR rT1 (.work 1) = some (.inr rT2, .work 1, .L) by decide)
theorem T1_0 : CM.δ (ix (.raw rT1)) (.work 0) = some (ix (.g0 EXH), .work 0, .R) := comp_raw prog (show prog.δR rT1 (.work 0) = some (.inl EXH, .work 0, .R) by decide)
theorem T2_1 : CM.δ (ix (.raw rT2)) (.work 1) = some (ix (.raw rT2), .work 1, .L) := comp_raw prog (show prog.δR rT2 (.work 1) = some (.inr rT2, .work 1, .L) by decide)
theorem T2_0 : CM.δ (ix (.raw rT2)) (.work 0) = some (ix (.raw rT3), .work 0, .R) := comp_raw prog (show prog.δR rT2 (.work 0) = some (.inr rT3, .work 0, .R) by decide)
theorem T3_1 : CM.δ (ix (.raw rT3)) (.work 1) = some (ix (.raw rT4), .work 0, .R) := comp_raw prog (show prog.δR rT3 (.work 1) = some (.inr rT4, .work 0, .R) by decide)
theorem T4_1 : CM.δ (ix (.raw rT4)) (.work 1) = some (ix (.raw rT4), .work 1, .R) := comp_raw prog (show prog.δR rT4 (.work 1) = some (.inr rT4, .work 1, .R) by decide)
theorem T4_0 : CM.δ (ix (.raw rT4)) (.work 0) = some (ix (.g0 GOL), .work 0, .L) := comp_raw prog (show prog.δR rT4 (.work 0) = some (.inl GOL, .work 0, .L) by decide)
theorem rep_comm : ∀ (b : Nat) (L : List (Fin 2)), (1 : Fin 2) :: (List.replicate b 1 ++ L) = List.replicate b 1 ++ 1 :: L
  | 0, _ => rfl
  | b + 1, L => by simp [List.replicate_succ, rep_comm b L]

theorem cd_sL : cd sL = [1, 0, 0, 0] := by decide

/-- **Tick** (mode A pay): one unit taken from the remainder, back at the loop head. -/
theorem tick (X : List (Fin 2)) (b : Nat) (rest : List Sym) :
    Reach CM (emb (X ++ 0 :: List.replicate (b + 1) 1) ⟨PAY1, [], sL :: rest⟩)
      (emb (X ++ 0 :: 0 :: List.replicate b 1) ⟨GOL, [], sL :: rest⟩) := by
  have a1 := lexitC (P := prog) (ls := []) (rs := rest) PAY1_L (X ++ 0 :: List.replicate (b + 1) 1)
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, encS_nil, List.append_nil, encS_cons, cd_sL] at a1
  -- T1 on the last 1
  have a2 := stepL CM (X ++ 0 :: List.replicate b 1) ([1, 0, 0, 0] ++ encS rest) T1_1
  -- T2 walks over the other b ones
  have a3 := walkL CM T2_1 b (X ++ [0]) (1 :: ([1, 0, 0, 0] ++ encS rest))
  have a4 := stepR CM X (List.replicate b 1 ++ 1 :: ([1, 0, 0, 0] ++ encS rest)) T2_0
  have a5 : step CM ⟨ix (.raw rT3), (X ++ [0]).length + 1, (X ++ [0]) ++ List.replicate (b + 1) 1 ++
      ([1, 0, 0, 0] ++ encS rest)⟩ = some ⟨ix (.raw rT4), (X ++ [0]).length + 2, (X ++ [0]) ++ 0 ::
      (List.replicate b 1 ++ ([1, 0, 0, 0] ++ encS rest))⟩ := by
    have := stepR CM (X ++ [0]) (List.replicate b 1 ++ ([1, 0, 0, 0] ++ encS rest)) T3_1
    simpa [List.replicate_succ] using this
  have a6 := walkR CM T4_1 (b + 1) (X ++ [0, 0]) ([0, 0, 0] ++ encS rest)
  have a7 := stepL CM (X ++ [0, 0] ++ List.replicate (b + 1) 1) ([0, 0] ++ encS rest) T4_0
  refine Reach.trans a1 ?_
  refine Reach.trans (Reach.cast (Reach.of_step a2) ?_ ?_ rfl rfl) ?_
  · simp; omega
  · simp [List.replicate_succ']
  refine Reach.trans (Reach.cast a3 ?_ ?_ rfl rfl) ?_
  · simp; omega
  · simp
  refine Reach.trans (Reach.cast (Reach.of_step a4) ?_ ?_ rfl rfl) ?_
  · simp
  · simp
  refine Reach.trans (Reach.cast (Reach.of_step a5) ?_ ?_ rfl rfl) ?_
  · simp
  · simp [List.replicate_succ]; exact rep_comm _ _
  refine Reach.trans (Reach.cast a6 ?_ ?_ rfl rfl) ?_
  · simp
  · simp [List.replicate_succ, rep_comm]
  refine Reach.cast (Reach.of_step a7) ?_ ?_ ?_ ?_
  · simp; omega
  · simp [List.replicate_succ']
  · simp [emb]; omega
  · simp [emb, cd_sL, List.replicate_succ']

/-- **Exhausted remainder**: the tick finds `0`, the run enters `EXH` (switch to mode B). -/
theorem tick_exh (X : List (Fin 2)) (rest : List Sym) :
    Reach CM (emb (X ++ [0]) ⟨PAY1, [], sL :: rest⟩) (emb (X ++ [0]) ⟨EXH, [], sL :: rest⟩) := by
  have a1 := lexitC (P := prog) (ls := []) (rs := rest) PAY1_L (X ++ [0])
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, encS_nil, List.append_nil] at a1
  have a2 := stepR CM X (encS (sL :: rest)) T1_0
  refine Reach.trans a1 (Reach.cast (Reach.of_step a2) ?_ ?_ ?_ ?_)
  · simp
  · simp
  · simp [emb]
  · simp [emb]

end DLBAParity.HwDec6.Loop
