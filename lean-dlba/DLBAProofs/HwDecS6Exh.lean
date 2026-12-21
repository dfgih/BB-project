import DLBAProofs.HwDecS6Rend

/-!
# S6U mode switch A → B: the remainder is exhausted, `L` becomes `Lm`, P0 is copied into Q (same
orientation), then one unit is paid in mode B (Q := P0 − 1).
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4

def CPf (v : Fin 2) : Fin p := if v = 0 then CP0 else CP1
def CQf (v : Fin 2) : Fin p := if v = 0 then CQ0 else CQ1
def unmd (x : Sym) : Sym := if x = sM0 then sD0 else if x = sM1 then sD1 else x

theorem CPa_md : ∀ b : Fin 2, prog.δL CPa (md b) = .go CPa (md b) .R := by decide
theorem CPa_dg : ∀ v : Fin 2, prog.δL CPa (dg v) = .go (CPf v) (md v) .R := by decide
theorem CP_dg : ∀ v b : Fin 2, prog.δL (CPf v) (dg b) = .go (CPf v) (dg b) .R := by decide
theorem CP_H : ∀ v : Fin 2, prog.δL (CPf v) sH = .go (CQf v) sH .R := by decide
theorem CQ_md : ∀ v b : Fin 2, prog.δL (CQf v) (md b) = .go (CQf v) (md b) .R := by decide
theorem CQ_dg : ∀ v w : Fin 2, prog.δL (CQf v) (dg w) = .go BK1 (md v) .L := by decide
theorem BK1_md : ∀ b : Fin 2, prog.δL BK1 (md b) = .go BK1 (id (md b)) .L := by decide
theorem BK1_H : prog.δL BK1 sH = .go BK2 sH .L := by decide
theorem BK2_md : ∀ b : Fin 2, prog.δL BK2 (md b) = .go BK2 (id (md b)) .L := by decide
theorem BK2_dg : ∀ b : Fin 2, prog.δL BK2 (dg b) = .go BK2 (id (dg b)) .L := by decide
theorem BK2_H : prog.δL BK2 sH = .go CPa sH .R := by decide
theorem CPa_H : prog.δL CPa sH = .go U1 sH .L := by decide
theorem U1_md : ∀ b : Fin 2, prog.δL U1 (md b) = .go U1 (unmd (md b)) .L := by decide
theorem U1_H : prog.δL U1 sH = .go U2 sH .R := by decide
theorem U2_dg : ∀ b : Fin 2, prog.δL U2 (dg b) = .go U2 (dg b) .R := by decide
theorem U2_H : prog.δL U2 sH = .go U3 sH .R := by decide
theorem U3_md : ∀ b : Fin 2, prog.δL U3 (md b) = .go U3 (unmd (md b)) .R := by decide
theorem U3_E : prog.δL U3 sE = .go DECB sE .L := by decide
theorem unmd_md (b : Fin 2) : unmd (md b) = dg b := by rcases fin2 b with rfl | rfl <;> rfl

theorem mem_md {x : Sym} {U : List (Fin 2)} (h : x ∈ U.map md) : ∃ b, x = md b := by
  simp only [List.mem_map] at h; obtain ⟨b, _, rfl⟩ := h; exact ⟨b, rfl⟩
theorem mem_dg {x : Sym} {U : List (Fin 2)} (h : x ∈ U.map dg) : ∃ b, x = dg b := by
  simp only [List.mem_map] at h; obtain ⟨b, _, rfl⟩ := h; exact ⟨b, rfl⟩

def isMd (x : Sym) : Bool := x.val == 2 || x.val == 3
theorem md_isMd {U : List (Fin 2)} : ∀ x ∈ U.map md, isMd x = true := by
  intro x hx; obtain ⟨b, rfl⟩ := mem_md hx; rcases fin2 b with rfl | rfl <;> rfl
theorem dg_isDig {U : List (Fin 2)} : ∀ x ∈ U.map dg, isDig x = true := by
  intro x hx; obtain ⟨b, rfl⟩ := mem_dg hx; rcases fin2 b with rfl | rfl <;> rfl
theorem CPa_mdW : ∀ x, isMd x = true → prog.δL CPa x = .go CPa x .R := by decide
theorem CP_dgW : ∀ v : Fin 2, ∀ x, isDig x = true → prog.δL (CPf v) x = .go (CPf v) x .R := by decide
theorem CQ_mdW : ∀ v : Fin 2, ∀ x, isMd x = true → prog.δL (CQf v) x = .go (CQf v) x .R := by decide
theorem BK1_W : ∀ x, isMd x = true → prog.δL BK1 x = .go BK1 (id x) .L := by decide
theorem BK2_W : ∀ x, (isMd x || isDig x) = true → prog.δL BK2 x = .go BK2 (id x) .L := by decide
theorem U1_W : ∀ x, isMd x = true → prog.δL U1 x = .go U1 (unmd x) .L := by decide
theorem U2_W : ∀ x, isDig x = true → prog.δL U2 x = .go U2 x .R := by decide
theorem U3_W : ∀ x, isMd x = true → prog.δL U3 x = .go U3 (unmd x) .R := by decide
theorem unmd_map (U : List (Fin 2)) : (U.map md).map unmd = U.map dg := by
  simp only [List.map_map]; apply List.map_congr_left; intro b _; exact unmd_md b

theorem copy_round (L0 : List Sym) (U : List (Fin 2)) (v : Fin 2) (V : List (Fin 2)) (w : Fin 2)
    (W : List (Fin 2)) (Z : List Sym) :
    LReach prog ⟨CPa, L0 ++ [sH], U.map md ++ dg v :: V.map dg ++ sH :: (U.map md ++ dg w :: W.map dg ++ sE :: Z)⟩
      ⟨CPa, L0 ++ [sH], (U ++ [v]).map md ++ V.map dg ++ sH :: ((U ++ [v]).map md ++ W.map dg ++ sE :: Z)⟩ := by
  have a1 := walkRb CPa_mdW (U.map md) (L0 ++ [sH])
    (dg v :: V.map dg ++ sH :: (U.map md ++ dg w :: W.map dg ++ sE :: Z)) md_isMd
  have a2 := LReach.of_step (lstepR (P := prog) (ls := L0 ++ [sH] ++ U.map md)
    (rs := V.map dg ++ sH :: (U.map md ++ dg w :: W.map dg ++ sE :: Z)) (CPa_dg v))
  have a3 := walkRb (CP_dgW v) (V.map dg) (L0 ++ [sH] ++ U.map md ++ [md v])
    (sH :: (U.map md ++ dg w :: W.map dg ++ sE :: Z)) dg_isDig
  have a4 := LReach.of_step (lstepR (P := prog) (ls := L0 ++ [sH] ++ U.map md ++ [md v] ++ V.map dg)
    (rs := U.map md ++ dg w :: W.map dg ++ sE :: Z) (CP_H v))
  have a5 := walkRb (CQ_mdW v) (U.map md) (L0 ++ [sH] ++ U.map md ++ [md v] ++ V.map dg ++ [sH])
    (dg w :: W.map dg ++ sE :: Z) md_isMd
  have a6 := stepWalkL (f := id) (CQ_dg v w) (L0 ++ [sH] ++ U.map md ++ [md v] ++ V.map dg) (U.map md) sH
    (W.map dg ++ sE :: Z) (fun x hx => BK1_W x (md_isMd x hx))
  have a7 := stepWalkL (f := id) BK1_H L0 (U.map md ++ [md v] ++ V.map dg) sH
    ((U.map md).map id ++ md v :: (W.map dg ++ sE :: Z)) (by
      intro x hx; apply BK2_W
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (h | h) | h
      · simp [md_isMd x h]
      · subst h; rcases fin2 v with rfl | rfl <;> rfl
      · simp [dg_isDig x h])
  have a8 := LReach.of_step (lstepR (P := prog) (ls := L0)
    (rs := (U.map md ++ [md v] ++ V.map dg).map id ++ sH :: ((U.map md).map id ++ md v :: (W.map dg ++ sE :: Z)))
    BK2_H)
  simp only [List.append_assoc, List.cons_append, List.map_id, List.singleton_append, List.nil_append,
    List.map_append, List.map_cons, List.map_nil] at a1 a2 a3 a4 a5 a6 a7 a8 ⊢
  exact a1.trans (a2.trans (a3.trans (a4.trans (a5.trans (a6.trans (a7.trans a8))))))

theorem copy_all (L0 Z : List Sym) :
    ∀ (V W U : List (Fin 2)), V.length = W.length →
      LReach prog ⟨CPa, L0 ++ [sH], U.map md ++ V.map dg ++ sH :: (U.map md ++ W.map dg ++ sE :: Z)⟩
        ⟨CPa, L0 ++ [sH], (U ++ V).map md ++ sH :: ((U ++ V).map md ++ sE :: Z)⟩
  | [], [], U, _ => by simpa using LReach.refl prog _
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | v :: V, w :: W, U, h => by
    have a := copy_round L0 U v V w W Z
    have b := copy_all L0 Z V W (U ++ [v]) (by simpa using h)
    simp only [List.map_cons, List.append_assoc, List.cons_append, List.singleton_append] at a b ⊢
    exact a.trans b

theorem copy_last (L0 Z : List Sym) (U : List (Fin 2)) :
    LReach prog ⟨CPa, L0 ++ [sH], U.map md ++ sH :: (U.map md ++ sE :: Z)⟩
      ⟨U3, L0 ++ sH :: U.map dg ++ sH :: U.map dg, sE :: Z⟩ := by
  have a1 := walkRb CPa_mdW (U.map md) (L0 ++ [sH]) (sH :: (U.map md ++ sE :: Z)) md_isMd
  have a2 := stepWalkL (f := unmd) CPa_H L0 (U.map md) sH (U.map md ++ sE :: Z)
    (fun x hx => U1_W x (md_isMd x hx))
  have a3 := LReach.of_step (lstepR (P := prog) (ls := L0)
    (rs := (U.map md).map unmd ++ sH :: (U.map md ++ sE :: Z)) U1_H)
  rw [unmd_map] at a2 a3
  have a4 := walkRb U2_W (U.map dg) (L0 ++ [sH]) (sH :: (U.map md ++ sE :: Z)) dg_isDig
  have a5 := LReach.of_step (lstepR (P := prog) (ls := L0 ++ [sH] ++ U.map dg)
    (rs := U.map md ++ sE :: Z) U2_H)
  have a6 := lwalkR (P := prog) (s := U3) (f := unmd) (U.map md) (L0 ++ [sH] ++ U.map dg ++ [sH]) (sE :: Z)
    (fun x hx => U3_W x (md_isMd x hx))
  rw [unmd_map] at a6
  simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at a1 a2 a3 a4 a5 a6 ⊢
  exact a1.trans (a2.trans (a3.trans (a4.trans (a5.trans a6))))

theorem EXH_L : prog.δL EXH sL = .go E1 sLm .R := by decide
theorem E1_W : ∀ x, notH x = true → prog.δL E1 x = .go E1 x .R := by decide
theorem E2_W : ∀ x, notH x = true → prog.δL E2 x = .go E2 x .R := by decide
theorem E3_W : ∀ x, notH x = true → prog.δL E3 x = .go E3 x .R := by decide
theorem E1_H : prog.δL E1 sH = .go E2 sH .R := by decide
theorem E2_H : prog.δL E2 sH = .go E3 sH .R := by decide
theorem E3_H : prog.δL E3 sH = .go CPa sH .R := by decide

/-- Decrement of Q from the step onto its last digit (generic in the state on the end marker). -/
theorem dec_core (s0 s : Fin p) (ε : Sym) (h0 : prog.δL s0 ε = .go s ε .L) (hs : s = DECB ∨ s = DECC)
    (Y Z : List Sym) (hYL : ∀ y ∈ Y, notL y = true) (k v : Nat) (hv : v + 1 < 2 ^ k) :
    LReach prog ⟨s0, sLm :: Y ++ qreg k (v + 1), ε :: Z⟩ ⟨GOL, [], sLm :: Y ++ qreg k v ++ ε :: Z⟩ := by
  obtain ⟨p, t, h1, h2⟩ := encL_dec k v hv
  have hq1 : qreg k (v + 1) = p.reverse.map dg ++ dg 1 :: List.replicate t sD0 := by
    simp [qreg, h1, List.map_replicate]; exact Or.inr rfl
  have hq0 : qreg k v = p.reverse.map dg ++ dg 0 :: List.replicate t sD1 := by
    simp [qreg, h2, List.map_replicate]; exact Or.inr rfl
  rw [hq1, hq0]
  have a3 := stepWalkL (f := decF) h0 ([sLm] ++ Y ++ p.reverse.map dg) (List.replicate t sD0) (dg 1) Z (by
    intro w hw; simp only [List.mem_replicate] at hw; rw [hw.2]; exact DEC_0 s hs)
  have a4 := toL (DEC_1 s hs) GOL_walk sLm (Y ++ p.reverse.map dg)
    ((List.replicate t sD0).map decF ++ ε :: Z) (by
      intro y hy; simp only [List.mem_append] at hy
      rcases hy with h | h
      · exact hYL y h
      · exact dgs_notL _ y h)
  have hm : (List.replicate t sD0).map decF = List.replicate t sD1 := by
    simp [List.map_replicate, decF]
  rw [hm] at a3 a4
  simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append, dg0, dg1] at a3 a4 ⊢
  exact a3.trans a4

/-- **Mode switch A → B and the first B pay**: `L → Lm`, Q := P0, then Q := P0 − 1. -/
theorem exh_pay (n : Nat) (T SIM Z : List Sym) (hT : ∀ x ∈ T, notH x = true ∧ notL x = true)
    (hS : ∀ x ∈ SIM, notH x = true ∧ notL x = true) (Q : List (Fin 2)) (k v : Nat) (hv : v + 1 < 2 ^ k)
    (hQ : Q.length = k) :
    LReach prog ⟨EXH, [], sL :: List.replicate n sD1 ++ sH :: T ++ sH :: SIM ++ sH :: qreg k (v + 1) ++
        sH :: Q.map dg ++ sE :: Z⟩
      ⟨GOL, [], sLm :: List.replicate n sD1 ++ sH :: T ++ sH :: SIM ++ sH :: qreg k (v + 1) ++
        sH :: qreg k v ++ sE :: Z⟩ := by
  have hD : qreg k (v + 1) = ((encL k (v + 1)).reverse).map dg := rfl
  generalize hDd : (encL k (v + 1)).reverse = D at hD
  have hDl : D.length = Q.length := by rw [← hDd, hQ]; simp [encL_length]
  rw [hD]
  have a1 := LReach.of_step (lstepR (P := prog) (ls := [])
    (rs := List.replicate n sD1 ++ sH :: T ++ sH :: SIM ++ sH :: D.map dg ++ sH :: Q.map dg ++ sE :: Z) EXH_L)
  have a2 := walkRb E1_W (List.replicate n sD1) [sLm]
    (sH :: T ++ sH :: SIM ++ sH :: D.map dg ++ sH :: Q.map dg ++ sE :: Z) (by
      intro x hx; simp only [List.mem_replicate] at hx; rw [hx.2]; rfl)
  have a3 := LReach.of_step (lstepR (P := prog) (ls := [sLm] ++ List.replicate n sD1)
    (rs := T ++ sH :: SIM ++ sH :: D.map dg ++ sH :: Q.map dg ++ sE :: Z) E1_H)
  have a4 := walkRb E2_W T ([sLm] ++ List.replicate n sD1 ++ [sH])
    (sH :: SIM ++ sH :: D.map dg ++ sH :: Q.map dg ++ sE :: Z) (fun x hx => (hT x hx).1)
  have a5 := LReach.of_step (lstepR (P := prog) (ls := [sLm] ++ List.replicate n sD1 ++ [sH] ++ T)
    (rs := SIM ++ sH :: D.map dg ++ sH :: Q.map dg ++ sE :: Z) E2_H)
  have a6 := walkRb E3_W SIM ([sLm] ++ List.replicate n sD1 ++ [sH] ++ T ++ [sH])
    (sH :: D.map dg ++ sH :: Q.map dg ++ sE :: Z) (fun x hx => (hS x hx).1)
  have a7 := LReach.of_step (lstepR (P := prog) (ls := [sLm] ++ List.replicate n sD1 ++ [sH] ++ T ++ [sH] ++ SIM)
    (rs := D.map dg ++ sH :: Q.map dg ++ sE :: Z) E3_H)
  have a8 := copy_all ([sLm] ++ List.replicate n sD1 ++ [sH] ++ T ++ [sH] ++ SIM) Z D Q [] hDl
  have a9 := copy_last ([sLm] ++ List.replicate n sD1 ++ [sH] ++ T ++ [sH] ++ SIM) Z D
  have hYL : ∀ y ∈ List.replicate n sD1 ++ sH :: T ++ sH :: SIM ++ sH :: D.map dg ++ [sH], notL y = true := by
    intro y hy
    simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hy
    rcases hy with ((((⟨_, h⟩ | h | h) | h | h) | h | h) | h)
    · subst h; rfl
    · subst h; rfl
    · exact (hT y h).2
    · subst h; rfl
    · exact (hS y h).2
    · subst h; rfl
    · exact dgs_notL _ y h
    · subst h; rfl
  have a10 := dec_core U3 DECB sE U3_E (Or.inl rfl)
    (List.replicate n sD1 ++ sH :: T ++ sH :: SIM ++ sH :: D.map dg ++ [sH]) Z hYL k v hv
  rw [hD] at a10
  simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append, List.map_nil,
    List.nil_append] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 ⊢
  exact a1.trans (a2.trans (a3.trans (a4.trans (a5.trans (a6.trans (a7.trans (a8.trans (a9.trans a10))))))))

end DLBAParity.HwDec6.Loop

/-!
# S6U the per-code loop: loop-head configurations `cfg` indexed by the number `u` of units paid,
`pay_unit` (one unit, any mode), and the loop invariant along the run of the simulated machine.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4

theorem step_wf {q : Nat} (M : Machine q) (c c' : Config q) (h : step M c = some c')
    (hh : c.head ≤ c.tape.length + 1) : c'.tape.length = c.tape.length ∧ c'.head ≤ c'.tape.length + 1 := by
  rcases c with ⟨s, hp, t⟩
  simp only at hh ⊢
  unfold step at h
  rcases hδ : M.δ s (read ⟨s, hp, t⟩) with _ | ⟨q', w, d⟩ <;> simp only [hδ] at h
  · cases h
  · rcases hr : read (⟨s, hp, t⟩ : Config q) with _ | a | _ <;> rcases w with _ | b | _ <;>
      simp only [hr] at h <;> (try cases h) <;> rcases d <;> simp only at h <;> split at h
    all_goals cases h
    all_goals (refine ⟨?_, ?_⟩ <;> simp <;> omega)

/-! ## The loop-head configurations -/

def mL (b u : Nat) : Sym := if u ≤ b then sL else sLm
def mE (b p0 u : Nat) : Sym := if u ≤ b + p0 then sE else sEm
def qv (b p0 K u : Nat) : Nat := if u ≤ b then 0 else if u ≤ b + p0 then b + p0 - u else b + p0 + 2 ^ K - u
def rawA (X : List (Fin 2)) (b u : Nat) : List (Fin 2) :=
  X ++ List.replicate (min u b + 1) 0 ++ List.replicate (b - u) 1

/-- Everything right of `N #`: table (ptr on the current state), SIM, P0, Q, end marker. -/
def body {n : Nat} (es : List (Ent n)) (c : Config n) (p0 K q : Nat) (ε : Sym) : List Sym :=
  tblA es 0 (4 * c.state.val) es.length 0 ++ sH :: (simS c.head c.tape ++ sH :: (qreg K p0 ++ sH ::
    (qreg K q ++ [ε])))

/-- The configuration in logical state `s` on the region start after `u` paid units. -/
def cfg {n : Nat} (s : Fin p) (es : List (Ent n)) (X : List (Fin 2)) (b p0 K : Nat) (c : Config n)
    (u : Nat) : Config (encSt p m).size :=
  emb (rawA X b u) ⟨s, [], hd (mL b u) n ++ body es c p0 K (qv b p0 K u) (mE b p0 u)⟩

theorem qreg_len (K v : Nat) : (qreg K v).length = K := by simp [qreg, encL_length]

theorem md_notL : ∀ b : Fin 2, notL (md b) = true := by decide
theorem simS_notL (h : Nat) (t : List (Fin 2)) : ∀ x ∈ simS h t, notL x = true := by
  intro x hx
  simp only [simS, List.mem_append, List.mem_cons, List.mem_map] at hx
  rcases hx with ⟨b, _, rfl⟩ | rfl | ⟨b, _, rfl⟩
  · exact dg_notL b
  · exact md_notL _
  · exact dg_notL b

theorem body_ok {n : Nat} (es : List (Ent n)) (c : Config n) (p0 K : Nat) :
    ∀ y ∈ List.replicate n sD1 ++ sH :: tblA es 0 (4 * c.state.val) es.length 0 ++ sH ::
      simS c.head c.tape ++ sH :: qreg K p0 ++ [sH], notL y = true ∧ notE y = true := by
  intro y hy
  simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hy
  rcases hy with (((((⟨_, h⟩ | h | h) | h | h) | h | h) | h)) <;>
    first
    | (subst h; exact ⟨rfl, rfl⟩)
    | exact ⟨notL_tbl _ _ _ _ _ y h, tblA_notE _ _ _ _ y h⟩
    | exact ⟨simS_notL _ _ y h, simS_notE _ _ y h⟩
    | exact ⟨dgs_notL _ y h, dgs_notE _ y h⟩

def Yb {n : Nat} (es : List (Ent n)) (c : Config n) (p0 K : Nat) : List Sym :=
  List.replicate n sD1 ++ sH :: tblA es 0 (4 * c.state.val) es.length 0 ++ sH ::
      simS c.head c.tape ++ sH :: qreg K p0 ++ [sH]

theorem reg_eq {n : Nat} (ℓ : Sym) (es : List (Ent n)) (c : Config n) (p0 K q : Nat) (ε : Sym) :
    hd ℓ n ++ body es c p0 K q ε = ℓ :: (Yb es c p0 K ++ qreg K q ++ [ε]) := by
  simp [hd, body, Yb]

theorem dg_notH' : ∀ b : Fin 2, notH (dg b) = true := by decide
theorem md_notH : ∀ b : Fin 2, notH (md b) = true := by decide
theorem simS_notH (h : Nat) (t : List (Fin 2)) : ∀ x ∈ simS h t, notH x = true := by
  intro x hx
  simp only [simS, List.mem_append, List.mem_cons, List.mem_map] at hx
  rcases hx with ⟨b, _, rfl⟩ | rfl | ⟨b, _, rfl⟩
  · exact dg_notH' b
  · exact md_notH _
  · exact dg_notH' b

theorem lift {c c' : LConf p} (h : LReach prog c c') (A : List (Fin 2)) : Reach CM (emb A c) (emb A c') :=
  LReach.comp h A

/-- **One unit paid, any mode** (u < U = b + p0 + 2^K). -/
theorem pay_unit {n : Nat} (es : List (Ent n)) (X : List (Fin 2)) (b p0 K : Nat) (hp0 : 1 ≤ p0)
    (hp0' : p0 < 2 ^ K) (c : Config n) (u : Nat) (hu : u < b + p0 + 2 ^ K) :
    Reach CM (cfg PAY1 es X b p0 K c u) (cfg GOL es X b p0 K c (u + 1)) := by
  unfold cfg
  rw [reg_eq, reg_eq]
  have hY := body_ok es c p0 K
  have hYL : ∀ y ∈ Yb es c p0 K, notL y = true := fun y h => (hY y h).1
  have hYE : ∀ y ∈ Yb es c p0 K, notE y = true := fun y h => (hY y h).2
  rcases Nat.lt_or_ge u b with h1 | h1
  · -- mode A, tick
    have e1 : rawA X b u = (X ++ List.replicate u 0) ++ 0 :: List.replicate (b - u - 1 + 1) 1 := by
      unfold rawA
      rw [Nat.min_eq_left (Nat.le_of_lt h1), show b - u - 1 + 1 = b - u by omega]
      simp [List.replicate_succ']
    have e2 : rawA X b (u + 1) = (X ++ List.replicate u 0) ++ 0 :: 0 :: List.replicate (b - u - 1) 1 := by
      unfold rawA
      rw [Nat.min_eq_left (show u + 1 ≤ b by omega), show b - (u + 1) = b - u - 1 by omega]
      simp [List.replicate_succ']
    simp only [mL, mE, qv, if_pos (Nat.le_of_lt h1), if_pos (show u + 1 ≤ b by omega),
      if_pos (show u ≤ b + p0 by omega), if_pos (show u + 1 ≤ b + p0 by omega), e1, e2]
    exact tick _ _ _
  rcases Nat.eq_or_lt_of_le h1 with h2 | h2
  · -- u = b: exhausted, switch to mode B
    subst h2
    have e1 : rawA X b b = (X ++ List.replicate b 0) ++ [0] := by
      simp [rawA, List.replicate_succ']
    have e2 : rawA X b (b + 1) = (X ++ List.replicate b 0) ++ [0] := by
      simp [rawA, List.replicate_succ']
    simp only [mL, mE, qv, if_pos (Nat.le_refl b), if_neg (show ¬ b + 1 ≤ b by omega),
      if_pos (show b ≤ b + p0 by omega), if_pos (show b + 1 ≤ b + p0 by omega), e1, e2]
    refine Reach.trans (tick_exh _ _) ?_
    have hq0 : qreg K 0 = ((encL K 0).reverse).map dg := rfl
    have a := exh_pay n (tblA es 0 (4 * c.state.val) es.length 0) (simS c.head c.tape) []
      (fun x hx => ⟨notH_tbl _ _ _ _ _ x hx, notL_tbl _ _ _ _ _ x hx⟩)
      (fun x hx => ⟨simS_notH _ _ x hx, simS_notL _ _ x hx⟩) ((encL K 0).reverse) K (p0 - 1)
      (by omega) (by simp [encL_length])
    rw [← hq0, show p0 - 1 + 1 = p0 by omega] at a
    have e3 : b + p0 - (b + 1) = p0 - 1 := by omega
    rw [e3]
    have := lift a ((X ++ List.replicate b 0) ++ [0])
    simp only [Yb, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at this ⊢
    exact this
  rcases Nat.lt_or_ge u (b + p0) with h3 | h3
  · -- mode B, Q−−
    have e1 : rawA X b (u + 1) = rawA X b u := by
      unfold rawA
      rw [Nat.min_eq_right (Nat.le_of_lt h2), Nat.min_eq_right (show b ≤ u + 1 by omega),
        show b - (u + 1) = 0 by omega, show b - u = 0 by omega]
    rw [e1]
    simp only [mL, mE, qv, if_neg (show ¬ u ≤ b by omega), if_neg (show ¬ u + 1 ≤ b by omega),
      if_pos (show u ≤ b + p0 by omega), if_pos (show u + 1 ≤ b + p0 by omega)]
    have e2 : b + p0 - u = (b + p0 - (u + 1)) + 1 := by omega
    rw [e2]
    have a := pay_dec DECB sE (Or.inl ⟨rfl, rfl⟩) (Yb es c p0 K) [] hYL hYE K (b + p0 - (u + 1)) (by omega)
    exact lift a _
  rcases Nat.eq_or_lt_of_le h3 with h4 | h4
  · -- u = b + p0: underflow, mode C
    subst h4
    have e1 : rawA X b (b + p0 + 1) = rawA X b (b + p0) := by
      unfold rawA
      rw [Nat.min_eq_right (show b ≤ b + p0 by omega), Nat.min_eq_right (show b ≤ b + p0 + 1 by omega),
        show b - (b + p0 + 1) = 0 by omega, show b - (b + p0) = 0 by omega]
    rw [e1]
    simp only [mL, mE, qv, if_neg (show ¬ b + p0 ≤ b by omega), if_neg (show ¬ b + p0 + 1 ≤ b by omega),
      if_pos (Nat.le_refl (b + p0)), if_neg (show ¬ b + p0 + 1 ≤ b + p0 by omega), Nat.sub_self]
    have e2 : b + p0 + 2 ^ K - (b + p0 + 1) = 2 ^ K - 1 := by omega
    rw [e2]
    have a := pay_ufB (List.replicate n sD1 ++ sH :: tblA es 0 (4 * c.state.val) es.length 0 ++ sH ::
      simS c.head c.tape ++ sH :: qreg K p0) [] (fun y h => hYL y (by unfold Yb; exact List.mem_append_left _ h))
      (fun y h => hYE y (by unfold Yb; exact List.mem_append_left _ h)) K
    have := lift a (rawA X b (b + p0))
    simp only [Yb, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at this ⊢
    exact this
  · -- mode C, Q−−
    have e1 : rawA X b (u + 1) = rawA X b u := by
      unfold rawA
      rw [Nat.min_eq_right (show b ≤ u by omega), Nat.min_eq_right (show b ≤ u + 1 by omega),
        show b - (u + 1) = 0 by omega, show b - u = 0 by omega]
    rw [e1]
    simp only [mL, mE, qv, if_neg (show ¬ u ≤ b by omega), if_neg (show ¬ u + 1 ≤ b by omega),
      if_neg (show ¬ u ≤ b + p0 by omega), if_neg (show ¬ u + 1 ≤ b + p0 by omega)]
    have e2 : b + p0 + 2 ^ K - u = (b + p0 + 2 ^ K - (u + 1)) + 1 := by omega
    rw [e2]
    have a := pay_dec DECC sEm (Or.inr ⟨rfl, rfl⟩) (Yb es c p0 K) [] hYL hYE K (b + p0 + 2 ^ K - (u + 1))
      (by omega)
    exact lift a _

theorem run_succ' {q : Nat} (M : Machine q) : ∀ (j : Nat) (c : Config q),
    run M (j + 1) c = (run M j c).bind (step M)
  | 0, c => by simp [run]
  | j + 1, c => by
    show (step M c).bind (run M (j + 1)) = ((step M c).bind (run M j)).bind (step M)
    cases step M c with
    | none => rfl
    | some c' => simp only [Option.bind_some]; exact run_succ' M j c'

theorem mL_ok (b u : Nat) : mL b u = sL ∨ mL b u = sLm := by unfold mL; split <;> simp

/-- One simulated step at the loop head, lifted to the raw machine. -/
theorem sim_cfg {n : Nat} (es : List (Ent n)) (hlen : es.length = 4 * n) (X : List (Fin 2)) (b p0 K : Nat)
    (c c' : Config n) (ht : c.tape.length = n) (hh : c.head ≤ c.tape.length + 1)
    (hs : step (decode (code es hlen)) c = some c') (u : Nat) :
    Reach CM (cfg GOL es X b p0 K c u) (cfg PAY1 es X b p0 K c' u) := by
  have a := sim_step (mL b u) (mL_ok b u) es hlen c c' ht hh hs (qreg K p0 ++ sH :: (qreg K (qv b p0 K u) ++
    [mE b p0 u]))
  have := lift a (rawA X b u)
  unfold cfg body
  simp only [List.append_assoc] at this ⊢
  exact this

/-- **The loop invariant**: after `j ≤ U` successful simulated steps the raw machine is at the loop head
of `run M j c0` with `j` units paid. -/
theorem loop {n : Nat} (es : List (Ent n)) (hlen : es.length = 4 * n) (X : List (Fin 2)) (b p0 K : Nat)
    (hp0 : 1 ≤ p0) (hp0' : p0 < 2 ^ K) (c0 : Config n) (ht0 : c0.tape.length = n)
    (hh0 : c0.head ≤ c0.tape.length + 1) :
    ∀ (j : Nat) (cj : Config n), j ≤ b + p0 + 2 ^ K → run (decode (code es hlen)) j c0 = some cj →
      Reach CM (cfg GOL es X b p0 K c0 0) (cfg GOL es X b p0 K cj j) ∧ cj.tape.length = n ∧
        cj.head ≤ cj.tape.length + 1
  | 0, cj, _, h => by cases h; exact ⟨Reach.refl _ _, ht0, hh0⟩
  | j + 1, cj, hj, h => by
    rw [run_succ'] at h
    cases hr : run (decode (code es hlen)) j c0 with
    | none => rw [hr] at h; cases h
    | some ci =>
      rw [hr, Option.bind_some] at h
      obtain ⟨r1, hti, hhi⟩ := loop es hlen X b p0 K hp0 hp0' c0 ht0 hh0 j ci (by omega) hr
      obtain ⟨hl, hh'⟩ := step_wf _ ci cj h hhi
      refine ⟨r1.trans ((sim_cfg es hlen X b p0 K ci cj hti hhi h j).trans
        (pay_unit es X b p0 K hp0 hp0' cj j (by omega))), by omega, hh'⟩

end DLBAParity.HwDec6.Loop

/-!
# S6U per-code outcomes: pass by a halt in mode A/B, pass by running past mode C, fail by a halt in
mode C.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4

/-- The configuration entering the odometer after a pass (everything reset). -/
def passCfg {n : Nat} (es : List (Ent n)) (hne : 0 < es.length) (X : List (Fin 2)) (b p0 K u : Nat)
    (ℓ : Sym) : Config (encSt p m).size :=
  emb (rawA X b u) ⟨OD4, hd ℓ n ++ [sBP], edig (es[0]'hne) ++ tblA (es.drop 1) 1 0 es.length 0 ++ sH ::
    (List.replicate 1 sD0 ++ sM0 :: List.replicate n sD0 ++ sH :: (qreg K p0 ++ sH ::
      List.replicate K sD0)) ++ [sE]⟩

theorem VERD_E : prog.δL VERD sE = .go RQ sE .L := by decide

theorem simS_len (h : Nat) (t : List (Fin 2)) (hh : h ≤ t.length + 1) : (simS h t).length = t.length + 2 := by
  unfold simS
  simp only [List.length_append, List.length_map, List.length_cons, List.length_take, List.length_drop]
  simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil]
  rw [Nat.min_eq_left (by omega)]; omega

theorem simS_dm (h : Nat) (t : List (Fin 2)) :
    ∀ x ∈ simS h t, (∃ b : Fin 2, x = dg b) ∨ ∃ b : Fin 2, x = md b := by
  intro x hx
  simp only [simS, List.mem_append, List.mem_cons, List.mem_map] at hx
  rcases hx with ⟨b, _, rfl⟩ | rfl | ⟨b, _, rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl ⟨b, rfl⟩

theorem qreg_split (K q : Nat) (hK : 1 ≤ K) : ∃ (Qi : List (Fin 2)) (qq : Fin 2), qreg K q = Qi.map dg ++ [dg qq] ∧ Qi.length + 1 = K := by
  rcases List.eq_nil_or_concat ((encL K q).reverse) with h | ⟨Qi, qq, h⟩
  · have := congrArg List.length h; simp [encL_length] at this; omega
  · refine ⟨Qi, qq, by simp [qreg, h], ?_⟩
    have := congrArg List.length h; simp [encL_length] at this; omega

/-- From `VERD` on `E` (pass): reset, ready for the odometer. -/
theorem verd_pass {n : Nat} (ℓ : Sym) (es : List (Ent n)) (hne : 0 < es.length) (P S : Nat) (h : Nat)
    (t : List (Fin 2)) (ht : t.length = n) (hh : h ≤ t.length + 1) (p0 K q : Nat) (hK : 1 ≤ K) :
    LReach prog ⟨VERD, hd ℓ n ++ tblA es 0 P S 0 ++ sH :: (simS h t ++ sH :: (qreg K p0 ++ sH :: qreg K q)),
        [sE]⟩
      ⟨OD4, hd ℓ n ++ [sBP], edig (es[0]'hne) ++ tblA (es.drop 1) 1 0 es.length 0 ++ sH ::
        (List.replicate 1 sD0 ++ sM0 :: List.replicate n sD0 ++ sH :: (qreg K p0 ++ sH ::
          List.replicate K sD0)) ++ [sE]⟩ := by
  obtain ⟨Qi, qq, hq, hl⟩ := qreg_split K q hK
  rw [hq]
  have a1 := LReach.of_step (lstepL (P := prog)
    (ls := hd ℓ n ++ tblA es 0 P S 0 ++ sH :: (simS h t ++ sH :: (qreg K p0 ++ sH :: Qi.map dg)))
    (x := dg qq) (rs := []) VERD_E)
  have a2 := reset_core ℓ es hne P S (simS h t) (simS_dm h t) n (by rw [simS_len h t hh, ht])
    ((encL K p0).reverse) Qi qq []
  rw [hl] at a2
  have e : qreg K p0 = ((encL K p0).reverse).map dg := rfl
  rw [e]
  simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at a1 a2 ⊢
  exact a1.trans a2

/-- **Pass by a halt in mode A or B** (the simulated machine halts at `t ≤ b + p0`). -/
theorem pass_halt {n : Nat} (es : List (Ent n)) (hlen : es.length = 4 * n) (hne : 0 < es.length)
    (X : List (Fin 2)) (b p0 K : Nat) (hp0 : 1 ≤ p0) (hp0' : p0 < 2 ^ K) (hK : 1 ≤ K)
    (c0 : Config n) (ht0 : c0.tape.length = n) (hh0 : c0.head ≤ c0.tape.length + 1)
    (t : Nat) (ct : Config n) (htb : t ≤ b + p0) (hr : run (decode (code es hlen)) t c0 = some ct)
    (hs : step (decode (code es hlen)) ct = none) :
    Reach CM (cfg GOL es X b p0 K c0 0) (passCfg es hne X b p0 K t (mL b t)) := by
  obtain ⟨r1, htt, hht⟩ := loop es hlen X b p0 K hp0 hp0' c0 ht0 hh0 t ct (by omega) hr
  obtain ⟨r, a⟩ := halt_step (mL b t) (mL_ok b t) es hlen ct hht hs (qreg K p0 ++ sH :: qreg K (qv b p0 K t)) []
    (mE b p0 t) (by
      intro x hx; simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with h | h | h
      · exact dgs_notE _ x h
      · subst h; rfl
      · exact dgs_notE _ x h)
  have hE : mE b p0 t = sE := by simp [mE, htb]
  rw [hE] at a
  have b2 := verd_pass (mL b t) es hne (4 * ct.state.val) (4 * ct.state.val + r.val) ct.head ct.tape htt hht p0 K
    (qv b p0 K t) hK
  refine r1.trans ?_
  have := lift (a.trans b2) (rawA X b t)
  unfold cfg body passCfg
  rw [hE]
  simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at this ⊢
  exact this

/-- **Pass by running past mode C**: the simulated machine takes `U + 1 = b + p0 + 2^K + 1` steps. -/
theorem pass_run {n : Nat} (es : List (Ent n)) (hlen : es.length = 4 * n) (hne : 0 < es.length)
    (X : List (Fin 2)) (b p0 k : Nat) (hp0 : 1 ≤ p0) (hp0' : p0 < 2 ^ (k + 1))
    (c0 : Config n) (ht0 : c0.tape.length = n) (hh0 : c0.head ≤ c0.tape.length + 1)
    (cU c' : Config n) (hr : run (decode (code es hlen)) (b + p0 + 2 ^ (k + 1)) c0 = some cU)
    (hs : step (decode (code es hlen)) cU = some c') :
    Reach CM (cfg GOL es X b p0 (k + 1) c0 0) (passCfg es hne X b p0 (k + 1) (b + p0 + 2 ^ (k + 1)) sLm) := by
  obtain ⟨r1, htt, hht⟩ := loop es hlen X b p0 (k + 1) hp0 hp0' c0 ht0 hh0 _ cU (Nat.le_refl _) hr
  have r2 := sim_cfg es hlen X b p0 (k + 1) cU c' htt hht hs (b + p0 + 2 ^ (k + 1))
  obtain ⟨ht', hh'⟩ := step_wf _ cU c' hs hht
  refine r1.trans (r2.trans ?_)
  have h2 := Nat.one_le_two_pow (n := k + 1)
  have hL : mL b (b + p0 + 2 ^ (k + 1)) = sLm := by simp [mL] <;> omega
  have hE : mE b p0 (b + p0 + 2 ^ (k + 1)) = sEm := by simp [mE] <;> omega
  have hq : qv b p0 (k + 1) (b + p0 + 2 ^ (k + 1)) = 0 := by simp [qv] <;> omega
  unfold cfg body passCfg
  rw [hL, hE, hq]
  have a := pay_ufC (List.replicate n sD1 ++ sH :: tblA es 0 (4 * c'.state.val) es.length 0 ++ sH ::
      simS c'.head c'.tape ++ sH :: qreg (k + 1) p0) []
    (fun y h => ((body_ok es c' p0 (k + 1)) y (List.mem_append_left _ h)).2) k
  have b2 := reset_core sLm es hne (4 * c'.state.val) es.length (simS c'.head c'.tape) (simS_dm _ _) n
    (by rw [simS_len _ _ hh', ht', htt]) ((encL (k + 1) p0).reverse) (List.replicate k 1) 1 []
  have e1 : (List.replicate k (1 : Fin 2)).map dg = List.replicate k sD1 := by simp [List.map_replicate]; exact Or.inr rfl
  rw [e1] at b2
  have e : qreg (k + 1) p0 = ((encL (k + 1) p0).reverse).map dg := rfl
  rw [← e] at b2
  simp only [hd, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append,
    List.length_replicate] at a b2 ⊢
  exact lift (a.trans b2) _

theorem VERD_Em : prog.δL VERD sEm = .go FAIL sEm .L := by decide
theorem FAIL_walk : ∀ x, notL x = true → prog.δL FAIL x = .go FAIL x .L := by decide
theorem FAIL_Lm : prog.δL FAIL sLm = .exit rO0 sL := by decide
theorem O0_0 : CM.δ (ix (.raw rO0)) (.work 0) = some (ix (.raw rO0), .work 0, .L) :=
  comp_raw prog (show prog.δR rO0 (.work 0) = some (.inr rO0, .work 0, .L) by decide)
theorem O0_1 : CM.δ (ix (.raw rO0)) (.work 1) = some (ix (.raw rO0), .work 1, .L) :=
  comp_raw prog (show prog.δR rO0 (.work 1) = some (.inr rO0, .work 1, .L) by decide)
theorem O0_l : CM.δ (ix (.raw rO0)) .lend = some (ix (.raw rOW0), .lend, .R) :=
  comp_raw prog (show prog.δR rO0 .lend = some (.inr rOW0, .lend, .R) by decide)
theorem OW0_w : ∀ a : Fin 2, CM.δ (ix (.raw rOW0)) (.work a) = some (ix (.raw rZ), .work 0, .L) := by
  intro a; rcases fin2 a with rfl | rfl
  · exact comp_raw prog (show prog.δR rOW0 (.work 0) = some (.inr rZ, .work 0, .L) by decide)
  · exact comp_raw prog (show prog.δR rOW0 (.work 1) = some (.inr rZ, .work 0, .L) by decide)
theorem Z_none : ∀ c : Cell, CM.δ (ix (.raw rZ)) c = none := by
  intro c
  apply comp_raw_none
  rcases c with _ | a | _
  · decide
  · rcases fin2 a with rfl | rfl <;> decide
  · decide

/-- `O0` walks left over any bits to the left end. -/
theorem O0_walk : ∀ (k : Nat) (A B : List (Fin 2)), A.length = k →
    Reach CM ⟨ix (.raw rO0), A.length, A ++ B⟩ ⟨ix (.raw rO0), 0, A ++ B⟩
  | 0, A, B, h => by simp at h; subst h; exact Reach.refl _ _
  | k + 1, A, B, h => by
    rcases List.eq_nil_or_concat A with h0 | ⟨A', x, rfl⟩
    · subst h0; simp at h
    · have hs := stepL CM A' B (show CM.δ (ix (.raw rO0)) (.work x) = some (ix (.raw rO0), .work x, .L) by
        rcases fin2 x with rfl | rfl
        · exact O0_0
        · exact O0_1)
      have ih := O0_walk k A' (x :: B) (by simp at h; omega)
      refine Reach.step_trans (by simpa using hs) ?_
      simpa using ih

/-- **Fail**: a halt in mode C. The raw machine writes `0` on the first cell and halts. -/
theorem fail_halt {n : Nat} (es : List (Ent n)) (hlen : es.length = 4 * n)
    (X : List (Fin 2)) (b p0 K : Nat) (hp0 : 1 ≤ p0) (hp0' : p0 < 2 ^ K)
    (c0 : Config n) (ht0 : c0.tape.length = n) (hh0 : c0.head ≤ c0.tape.length + 1)
    (t : Nat) (ct : Config n) (htb : b + p0 < t) (htU : t ≤ b + p0 + 2 ^ K)
    (hr : run (decode (code es hlen)) t c0 = some ct) (hs : step (decode (code es hlen)) ct = none) :
    ∃ T', Reach CM (cfg GOL es X b p0 K c0 0) ⟨ix (.raw rZ), 0, 0 :: T'⟩ ∧
      step CM ⟨ix (.raw rZ), 0, 0 :: T'⟩ = none := by
  obtain ⟨r1, htt, hht⟩ := loop es hlen X b p0 K hp0 hp0' c0 ht0 hh0 t ct htU hr
  obtain ⟨r, a⟩ := halt_step (mL b t) (mL_ok b t) es hlen ct hht hs (qreg K p0 ++ sH :: qreg K (qv b p0 K t)) []
    (mE b p0 t) (by
      intro x hx; simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with h | h | h
      · exact dgs_notE _ x h
      · subst h; rfl
      · exact dgs_notE _ x h)
  have hE : mE b p0 t = sEm := by simp [mE]; omega
  have hL : mL b t = sLm := by simp [mL]; omega
  rw [hE, hL] at a
  generalize hY : List.replicate n sD1 ++ sH :: tblA es 0 (4 * ct.state.val) (4 * ct.state.val + r.val) 0 ++
    sH :: (simS ct.head ct.tape ++ sH :: (qreg K p0 ++ sH :: qreg K (qv b p0 K t))) = Y
  have hYL : ∀ y ∈ Y, notL y = true := by
    rw [← hY]; intro y hy
    simp only [List.mem_append, List.mem_cons, List.mem_replicate] at hy
    rcases hy with (⟨_, h⟩ | h | h) | h | h | h | h | h
    · subst h; rfl
    · subst h; rfl
    · exact notL_tbl _ _ _ _ _ y h
    · subst h; rfl
    · exact simS_notL _ _ y h
    · subst h; rfl
    · exact dgs_notL _ y h
    · rcases h with h | h
      · subst h; rfl
      · exact dgs_notL _ y h
  have a' : LReach prog (⟨GOL, [], hd sLm n ++ body es ct p0 K (qv b p0 K t) sEm⟩ : LConf p)
      ⟨VERD, sLm :: Y, [sEm]⟩ := by
    rw [← hY]; unfold body
    simp only [hd, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at a ⊢
    exact a
  have a2 := toL VERD_Em FAIL_walk sLm Y [] hYL
  have r2 := lift (a'.trans a2) (rawA X b t)
  have r3 := lexitC (P := prog) (ls := []) (rs := Y ++ [sEm]) FAIL_Lm (rawA X b t)
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, encS_nil, List.append_nil] at r3
  have r4 := O0_walk _ (rawA X b t) (encS (sL :: (Y ++ [sEm]))) rfl
  obtain ⟨a0, T0, hA⟩ : ∃ a0 T0, rawA X b t ++ encS (sL :: (Y ++ [sEm])) = a0 :: T0 := by
    unfold rawA; cases X <;> simp [List.replicate_succ]
  rw [hA] at r4
  have r5 := Reach.of_step (stepLend CM (a0 :: T0) O0_l)
  have r6 := Reach.of_step (stepL CM [] T0 (OW0_w a0))
  refine ⟨T0, ?_, ?_⟩
  · refine r1.trans ?_
    unfold cfg
    rw [hE, hL]
    refine r2.trans (r3.trans ?_)
    rw [hA]
    exact r4.trans (r5.trans (by simpa using r6))
  · simp [step, read, Z_none]

end DLBAParity.HwDec6.Loop
