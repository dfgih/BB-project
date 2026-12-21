import DLBAProofs.HwDecS6Build1

/-!
# S6U build, part 4: the march (P0 := 4·#symbols + 2), generic over the layout.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4 DLBAParity.HwDec6.Ins

def mkS (x : Sym) : Sym :=
  if x = sD0 then sM0 else if x = sD1 then sM1 else if x = sB then sBS else if x = sBP then sBB else
  if x = sH then sHm else if x = sE then sEm else x
def umk (x : Sym) : Sym :=
  if x = sM0 then sD0 else if x = sM1 then sD1 else if x = sBS then sB else if x = sBB then sBP else
  if x = sHm then sH else if x = sEm then sE else x
def isMk (x : Sym) : Bool := decide (x = sM0 ∨ x = sM1 ∨ x = sBS ∨ x = sBB ∨ x = sHm ∨ x = sEm)
def isU (x : Sym) : Bool := decide (x = sD0 ∨ x = sD1 ∨ x = sB ∨ x = sBP ∨ x = sH ∨ x = sE)
def isHl (x : Sym) : Bool := decide (x = sH ∨ x = sHm)
def isDg (x : Sym) : Bool := decide (x.val < 4)
def bitS (x : Sym) : Nat := x.val % 2
def flp (x : Sym) : Sym :=
  if x = sD0 then sD1 else if x = sD1 then sD0 else if x = sM0 then sM1 else if x = sM1 then sM0 else x
def nL (x : Sym) : Bool := decide (x ≠ sL ∧ x ≠ sLm ∧ x.val ≠ 10 ∧ x.val ≠ 11)

/-! ## Symbol facts -/
theorem umk_mkS : ∀ x, isU x = true → umk (mkS x) = x := by decide
theorem isMk_mkS : ∀ x, isU x = true → isMk (mkS x) = true := by decide
theorem umk_U : ∀ x, isU x = true → umk x = x := by decide
theorem isMk_U : ∀ x, isU x = true → isMk x = false := by decide
theorem umk_of_nMk : ∀ x, isMk x = false → umk x = x := by decide
theorem isHl_umk : ∀ x, isHl (umk x) = isHl x := by decide
theorem nL_umk : ∀ x, nL (umk x) = true → nL x = true := by decide
theorem U_nL : ∀ x, isU x = true → nL x = true := by decide
theorem umk_D0 : ∀ x, umk x = sD0 → isDg x = true ∧ bitS x = 0 := by decide
theorem umk_D1 : ∀ x, umk x = sD1 → isDg x = true ∧ bitS x = 1 := by decide
theorem umk_flp : ∀ x, umk (flp x) = flp (umk x) := by decide
theorem isMk_flp : ∀ x, isMk (flp x) = isMk x := by decide
theorem umk_E : ∀ x, umk x = sE → isMk x = true → x = sEm := by decide
theorem umk_H : ∀ x, umk x = sH → isHl x = true := by decide

/-! ## Program facts -/
theorem wl_MRa : ∀ x, nL x = true → prog.δL MR_a x = .go MR_a x .L := by decide
theorem wl_MRg : ∀ x, nL x = true → prog.δL MR_g x = .go MR_g x .L := by decide
theorem wl_MRr : ∀ x, nL x = true → prog.δL MR_r x = .go MR_r x .L := by decide
theorem wl_MRz : ∀ x, nL x = true → prog.δL MR_z x = .go MR_z x .L := by decide
theorem wl_SMa : ∀ x, nL x = true → prog.δL SM_a x = .go SM_a x .L := by decide
theorem lL_MRa : prog.δL MR_a sL = .go MR_mk sL .R := by decide
theorem lL_MRg : prog.δL MR_g sL = .go MR_h0 sL .R := by decide
theorem lL_MRr : prog.δL MR_r sL = .go MR_f sL .R := by decide
theorem lL_MRz : prog.δL MR_z sL = .go MZ_h0 sL .R := by decide
theorem lL_SMa : prog.δL SM_a sL = .go SM_h0 sL .R := by decide
theorem mk_MR : ∀ x, isU x = true → prog.δL MR_mk x = .go MR_g (mkS x) .L := by decide
theorem hw_MR0 : ∀ x, isHl x = false → nL x = true → prog.δL MR_h0 x = .go MR_h0 x .R := by decide
theorem hw_MR1 : ∀ x, isHl x = false → nL x = true → prog.δL MR_h1 x = .go MR_h1 x .R := by decide
theorem hw_MR2 : ∀ x, isHl x = false → nL x = true → prog.δL MR_h2 x = .go MR_h2 x .R := by decide
theorem hw_MR3 : ∀ x, isHl x = false → nL x = true → prog.δL MR_h3 x = .go MR_h3 x .R := by decide
theorem hh_MR0 : ∀ x, isHl x = true → prog.δL MR_h0 x = .go MR_h1 x .R := by decide
theorem hh_MR1 : ∀ x, isHl x = true → prog.δL MR_h1 x = .go MR_h2 x .R := by decide
theorem hh_MR2 : ∀ x, isHl x = true → prog.δL MR_h2 x = .go MR_h3 x .R := by decide
theorem hh_MR3 : ∀ x, isHl x = true → prog.δL MR_h3 x = .go MR_b0 x .L := by decide
theorem hw_MZ0 : ∀ x, isHl x = false → nL x = true → prog.δL MZ_h0 x = .go MZ_h0 x .R := by decide
theorem hw_MZ1 : ∀ x, isHl x = false → nL x = true → prog.δL MZ_h1 x = .go MZ_h1 x .R := by decide
theorem hw_MZ2 : ∀ x, isHl x = false → nL x = true → prog.δL MZ_h2 x = .go MZ_h2 x .R := by decide
theorem hw_MZ3 : ∀ x, isHl x = false → nL x = true → prog.δL MZ_h3 x = .go MZ_h3 x .R := by decide
theorem hh_MZ0 : ∀ x, isHl x = true → prog.δL MZ_h0 x = .go MZ_h1 x .R := by decide
theorem hh_MZ1 : ∀ x, isHl x = true → prog.δL MZ_h1 x = .go MZ_h2 x .R := by decide
theorem hh_MZ2 : ∀ x, isHl x = true → prog.δL MZ_h2 x = .go MZ_h3 x .R := by decide
theorem hh_MZ3 : ∀ x, isHl x = true → prog.δL MZ_h3 x = .go MZ_b0 x .L := by decide
theorem hw_SM0 : ∀ x, isHl x = false → nL x = true → prog.δL SM_h0 x = .go SM_h0 x .R := by decide
theorem hw_SM1 : ∀ x, isHl x = false → nL x = true → prog.δL SM_h1 x = .go SM_h1 x .R := by decide
theorem hh_SM0 : ∀ x, isHl x = true → prog.δL SM_h0 x = .go SM_h1 x .R := by decide
theorem hh_SM1 : ∀ x, isHl x = true → prog.δL SM_h1 x = .go SM_p0 x .R := by decide
theorem b0_MR : ∀ x, isDg x = true → prog.δL MR_b0 x = .go MR_b1 x .L := by decide
theorem b1_MR : ∀ x, isDg x = true → prog.δL MR_b1 x = .go MR_b2 x .L := by decide
theorem b2_one : ∀ x, isDg x = true → bitS x = 1 → prog.δL MR_b2 x = .go MR_b2 (flp x) .L := by decide
theorem b2_zero : ∀ x, isDg x = true → bitS x = 0 → prog.δL MR_b2 x = .go MR_r (flp x) .L := by decide
theorem f_walk : ∀ x, isMk x = false → nL x = true → prog.δL MR_f x = .go MR_f x .R := by decide
theorem f_mk : ∀ x, isMk x = true → x ≠ sEm → prog.δL MR_f x = .go MR_mk (umk x) .R := by decide
theorem f_Em : prog.δL MR_f sEm = .go MR_z sE .L := by decide
theorem b0_MZ : ∀ x, isDg x = true → prog.δL MZ_b0 x = .go MZ_b1 x .L := by decide
theorem b1_MZ : prog.δL MZ_b1 sD0 = .go SM_a sD1 .L := by decide
theorem p0_SM : prog.δL SM_p0 sD0 = .go SM_p1 sD0 .R := by decide
theorem p1_SM : prog.δL SM_p1 sD0 = .go GOL sM0 .L := by decide

/-! ## Generic walks -/

/-- Walk left to `L`, step right into `s'`. -/
theorem toLeft {s s' : Fin p} (hw : ∀ x, nL x = true → prog.δL s x = .go s x .L)
    (hL : prog.δL s sL = .go s' sL .R) (Z : List Sym) (hZ : ∀ x ∈ Z, nL x = true) :
    ∀ l r, l ++ r = sL :: Z → r ≠ [] → LReach prog ⟨s, l, r⟩ ⟨s', [sL], Z⟩
  | [], r, h, _ => by
    simp at h; subst h
    exact LReach.of_step (by simpa using lstepR (P := prog) (ls := []) (rs := Z) hL)
  | x :: l', r, h, hr => by
    simp at h; obtain ⟨rfl, h⟩ := h
    obtain ⟨y, r', rfl⟩ : ∃ y r', r = y :: r' := by
      cases r with
      | nil => exact absurd rfl hr
      | cons y r' => exact ⟨y, r', rfl⟩
    have w := walkLb (s := s) (g := nL) hw [] l' r' sL y (by
      intro w hw'; simp at hw'
      rcases hw' with rfl | hw'
      · exact hZ _ (by rw [← h]; simp)
      · exact hZ _ (by rw [← h]; simp [hw']))
    have s2 := lstepR (P := prog) (ls := []) (rs := l' ++ y :: r') hL
    refine (by simpa using w : LReach prog _ _).trans (LReach.of_step ?_)
    rw [← h]; simpa using s2

/-- Walk right to the next `H`-like symbol and step over it. -/
theorem toHR {s s' : Fin p} (hw : ∀ x, isHl x = false → nL x = true → prog.δL s x = .go s x .R)
    (hh : ∀ x, isHl x = true → prog.δL s x = .go s' x .R) (ls A R : List Sym) (h : Sym)
    (hA : ∀ x ∈ A, isHl x = false ∧ nL x = true) (hH : isHl h = true) :
    LReach prog ⟨s, ls, A ++ h :: R⟩ ⟨s', ls ++ A ++ [h], R⟩ := by
  have w := walkRb (s := s) (g := fun x => !isHl x && nL x)
    (by intro x hx; simp at hx; exact hw x (by simpa using hx.1) hx.2) A ls (h :: R)
    (by intro y hy; have := hA y hy; simp [this.1, this.2])
  exact w.trans (LReach.of_step (by simpa using lstepR (P := prog) (ls := ls ++ A) (rs := R) (hh h hH)))

/-- The `+4` increment: skip two digits, carry over ones, stop on a zero. -/
theorem incr (ls X C rest : List Sym) (z y1 y0 : Sym) (Y : List Sym) (w : Sym) (hYw : ls ++ X = Y ++ [w])
    (hz : isDg z = true ∧ bitS z = 0) (hC : ∀ c ∈ C, isDg c = true ∧ bitS c = 1)
    (h1 : isDg y1 = true) (h0 : isDg y0 = true) :
    LReach prog ⟨MR_b0, ls ++ X ++ z :: C ++ [y1], y0 :: rest⟩
      ⟨MR_r, Y, w :: flp z :: C.map flp ++ y1 :: y0 :: rest⟩ := by
  have s0 := lstepL (P := prog) (ls := ls ++ X ++ z :: C) (x := y1) (rs := rest) (b0_MR y0 h0)
  refine LReach.step_trans (by simpa using s0) ?_
  rcases List.eq_nil_or_concat C with rfl | ⟨C', c, rfl⟩
  · have s1 := lstepL (P := prog) (ls := ls ++ X) (x := z) (rs := y0 :: rest) (b1_MR y1 h1)
    have s2 := lstepL (P := prog) (ls := Y) (x := w) (rs := y1 :: y0 :: rest) (b2_zero z hz.1 hz.2)
    refine LReach.step_trans (by simpa using s1) (LReach.of_step ?_)
    rw [hYw]; simpa using s2
  · have s1 := lstepL (P := prog) (ls := ls ++ X ++ z :: C') (x := c) (rs := y0 :: rest) (b1_MR y1 h1)
    have wk := lwalkL (P := prog) (s := MR_b2) (f := flp) (ls ++ X) z C'.reverse (y1 :: y0 :: rest) c (by
      intro u hu; simp at hu
      have hu' : u ∈ C'.concat c := by rcases hu with rfl | hu <;> simp [*]
      exact b2_one u (hC u hu').1 (hC u hu').2)
    have s2 := lstepL (P := prog) (ls := Y) (x := w) (rs := (C'.reverse.reverse ++ [c]).map flp ++ y1 :: y0 :: rest)
      (b2_zero z hz.1 hz.2)
    refine LReach.step_trans (by simpa using s1) ?_
    refine (by simpa using wk : LReach prog _ _).trans (LReach.of_step ?_)
    rw [hYw]; simpa using s2

/-- Find the mark: walk right over unmarked symbols, unmark, step right. -/
theorem mfind (U V : List Sym) (m : Sym) (hU : ∀ u ∈ U, isMk u = false ∧ nL u = true) (hm : isMk m = true)
    (hE : m ≠ sEm) :
    LReach prog ⟨MR_f, [sL], U ++ m :: V⟩ ⟨MR_mk, [sL] ++ U ++ [umk m], V⟩ := by
  have w := walkRb (s := MR_f) (g := fun x => !isMk x && nL x)
    (by intro x hx; simp at hx; exact f_walk x (by simpa using hx.1) hx.2) U [sL] (m :: V)
    (by intro y hy; have := hU y hy; simp [this.1, this.2])
  exact w.trans (LReach.of_step (by simpa using lstepR (P := prog) (ls := [sL] ++ U) (rs := V) (f_mk m hm hE)))

theorem mfindE (U V : List Sym) (hU : ∀ u ∈ U, isMk u = false ∧ nL u = true) (Y : List Sym) (w : Sym)
    (hY : [sL] ++ U = Y ++ [w]) :
    LReach prog ⟨MR_f, [sL], U ++ sEm :: V⟩ ⟨MR_z, Y, w :: sE :: V⟩ := by
  have wk := walkRb (s := MR_f) (g := fun x => !isMk x && nL x)
    (by intro x hx; simp at hx; exact f_walk x (by simpa using hx.1) hx.2) U [sL] (sEm :: V)
    (by intro y hy; have := hU y hy; simp [this.1, this.2])
  refine wk.trans (LReach.of_step ?_)
  rw [hY]; simpa using lstepL (P := prog) (ls := Y) (x := w) (rs := V) f_Em

/-! ## The counter field -/

theorem encL_4 (K w : Nat) : encL (K + 2) (4 * w) = 0 :: 0 :: encL K w := by
  have a1 : (4 * w) % 2 = 0 := by omega
  have a2 : (4 * w) / 2 = 2 * w := by omega
  have a3 : (2 * w) % 2 = 0 := by omega
  have a4 : (2 * w) / 2 = w := by omega
  simp [encL, a1, a2, a3, a4]

theorem dg0' : dg 0 = sD0 := by decide
theorem dg1' : dg 1 = sD1 := by decide
theorem dgU : ∀ b, isU (dg b) = true := by decide
theorem dgE : ∀ b, dg b ≠ sE := by decide
theorem dgDg : ∀ b, isDg (dg b) = true := by decide
theorem Dg_nH : ∀ x, isDg x = true → isHl x = false ∧ nL x = true := by decide
theorem flp_D0 : flp sD0 = sD1 := by decide
theorem flp_D1 : flp sD1 = sD0 := by decide
theorem umk_Dg : ∀ x, isDg (umk x) = true → isDg x = true := by decide

theorem qreg_inc (K w : Nat) (hw : w + 1 < 2 ^ K) : ∃ (P : List Sym) (t : Nat),
    qreg (K + 2) (4 * w) = P ++ sD0 :: List.replicate t sD1 ++ [sD0, sD0] ∧
    qreg (K + 2) (4 * (w + 1)) = P ++ sD1 :: List.replicate t sD0 ++ [sD0, sD0] ∧
    (∀ x ∈ P, isU x = true ∧ isDg x = true) := by
  obtain ⟨p, t, h1, h2⟩ := encL_dec K w hw
  refine ⟨p.reverse.map dg, t, ?_, ?_, ?_⟩
  · simp [qreg, encL_4, h2, List.map_replicate, dg0', dg1']
  · simp [qreg, encL_4, h1, List.map_replicate, dg0', dg1']
  · intro x hx; simp only [List.mem_map, List.mem_reverse] at hx; obtain ⟨b, _, rfl⟩ := hx
    exact ⟨dgU b, dgDg b⟩

theorem qreg_U (K v : Nat) : ∀ x ∈ qreg K v, isU x = true := by
  intro x hx; simp only [qreg, List.mem_map, List.mem_reverse] at hx; obtain ⟨b, _, rfl⟩ := hx; exact dgU b

/-- The content during the march: `A1 H A2 H A3 H field H A5`. -/
def Wl (A1 A2 A3 A5 : List Sym) (K v : Nat) : List Sym :=
  A1 ++ sH :: (A2 ++ sH :: (A3 ++ sH :: (qreg K v ++ sH :: A5)))

structure Lay (A1 A2 A3 A5' : List Sym) : Prop where
  h1 : ∀ x ∈ A1, isU x = true ∧ isHl x = false ∧ x ≠ sE
  h2 : ∀ x ∈ A2, isU x = true ∧ isHl x = false ∧ x ≠ sE
  h3 : ∀ x ∈ A3, isU x = true ∧ isHl x = false ∧ x ≠ sE
  h5 : ∀ x ∈ A5', isU x = true ∧ x ≠ sE

theorem Wl_U {A1 A2 A3 A5' : List Sym} (hl : Lay A1 A2 A3 A5') (K v : Nat) :
    ∀ x ∈ Wl A1 A2 A3 (A5' ++ [sE]) K v, isU x = true := by
  intro x hx
  simp only [Wl, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
  rcases hx with hx | rfl | hx | rfl | hx | rfl | hx | rfl | hx | rfl
  all_goals first | rfl | exact (hl.h1 x hx).1 | exact (hl.h2 x hx).1 | exact (hl.h3 x hx).1 |
    exact qreg_U K v x hx | exact (hl.h5 x hx).1

theorem Wl_E {A1 A2 A3 A5' : List Sym} (hl : Lay A1 A2 A3 A5') (K v : Nat) :
    ∃ Pre, Wl A1 A2 A3 (A5' ++ [sE]) K v = Pre ++ [sE] ∧ sE ∉ Pre := by
  refine ⟨A1 ++ sH :: (A2 ++ sH :: (A3 ++ sH :: (qreg K v ++ sH :: A5'))), by simp [Wl], ?_⟩
  intro hx
  simp only [List.mem_append, List.mem_cons] at hx
  rcases hx with hx | h | hx | h | hx | h | hx | h | hx
  · exact (hl.h1 _ hx).2.2 rfl
  · exact absurd h (by decide)
  · exact (hl.h2 _ hx).2.2 rfl
  · exact absurd h (by decide)
  · exact (hl.h3 _ hx).2.2 rfl
  · exact absurd h (by decide)
  · simp only [qreg, List.mem_map, List.mem_reverse] at hx; obtain ⟨b, _, hb⟩ := hx; exact dgE b hb
  · exact absurd h (by decide)
  · exact (hl.h5 _ hx).2 rfl

theorem E_last {Pre P Q : List Sym} (hPre : sE ∉ Pre) (h : P ++ sE :: Q = Pre ++ [sE]) : Q = [] := by
  rcases List.eq_nil_or_concat Q with rfl | ⟨Q', q, rfl⟩
  · rfl
  · exfalso
    have : P ++ sE :: Q' = Pre ∧ q = sE := by
      have h' : (P ++ sE :: Q') ++ [q] = Pre ++ [sE] := by simpa using h
      exact ⟨List.append_inj_left' h' rfl, by simpa using List.append_inj_right' h' rfl⟩
    exact hPre (by rw [← this.1]; simp)

theorem mkS_nL : ∀ x, isU x = true → nL (mkS x) = true := by decide
theorem isU_nH_nL : ∀ x, isU x = true → nL x = true := by decide

theorem map_umk_U (L : List Sym) (h : ∀ x ∈ L, isU x = true) : L.map umk = L := by
  conv => rhs; rw [← List.map_id L]
  exact List.map_congr_left (fun x hx => umk_U x (h x hx))

theorem map_umk_nMk (L : List Sym) (h : ∀ x ∈ L, isMk x = false) : L.map umk = L := by
  conv => rhs; rw [← List.map_id L]
  exact List.map_congr_left (fun x hx => umk_of_nMk x (h x hx))

/-- The marked content decomposes like its unmarked image. -/
theorem decomp {A1 A2 A3 A5 Fq : List Sym} (Cm : List Sym)
    (h : Cm.map umk = A1 ++ sH :: (A2 ++ sH :: (A3 ++ sH :: (Fq ++ sH :: A5)))) :
    ∃ B1 h1 B2 h2 B3 h3 Fz h4 B5, Cm = B1 ++ h1 :: (B2 ++ h2 :: (B3 ++ h3 :: (Fz ++ h4 :: B5))) ∧
      B1.map umk = A1 ∧ umk h1 = sH ∧ B2.map umk = A2 ∧ umk h2 = sH ∧ B3.map umk = A3 ∧ umk h3 = sH ∧
      Fz.map umk = Fq ∧ umk h4 = sH ∧ B5.map umk = A5 := by
  obtain ⟨B1, R1, rfl, e1, f1⟩ := List.map_eq_append_iff.1 h
  obtain ⟨h1, R1, rfl, e2, f1⟩ := List.map_eq_cons_iff.1 f1
  obtain ⟨B2, R2, rfl, e3, f2⟩ := List.map_eq_append_iff.1 f1
  obtain ⟨h2, R2, rfl, e4, f2⟩ := List.map_eq_cons_iff.1 f2
  obtain ⟨B3, R3, rfl, e5, f3⟩ := List.map_eq_append_iff.1 f2
  obtain ⟨h3, R3, rfl, e6, f3⟩ := List.map_eq_cons_iff.1 f3
  obtain ⟨Fz, R4, rfl, e7, f4⟩ := List.map_eq_append_iff.1 f3
  obtain ⟨h4, B5, rfl, e8, e9⟩ := List.map_eq_cons_iff.1 f4
  exact ⟨B1, h1, B2, h2, B3, h3, Fz, h4, B5, rfl, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩

theorem nH_of {B A : List Sym} (h : B.map umk = A) (hA : ∀ x ∈ A, isU x = true ∧ isHl x = false ∧ x ≠ sE) :
    ∀ x ∈ B, isHl x = false ∧ nL x = true := by
  intro x hx
  have hm : umk x ∈ A := by rw [← h]; exact List.mem_map_of_mem hx
  have := hA _ hm
  exact ⟨by rw [← isHl_umk]; exact this.2.1, nL_umk x (isU_nH_nL _ this.1)⟩

theorem dg_of {F : List Sym} {P : List Sym} {t : Nat}
    (h : F.map umk = P ++ sD0 :: List.replicate t sD1 ++ [sD0, sD0]) :
    ∃ X z C y1 y0, F = X ++ z :: C ++ [y1, y0] ∧ X.map umk = P ∧ umk z = sD0 ∧ C.map umk = List.replicate t sD1 ∧
      umk y1 = sD0 ∧ umk y0 = sD0 := by
  have h' : F.map umk = P ++ (sD0 :: (List.replicate t sD1 ++ [sD0, sD0])) := by simpa using h
  obtain ⟨X, R, rfl, e1, f1⟩ := List.map_eq_append_iff.1 h'
  obtain ⟨z, R, rfl, e2, f1⟩ := List.map_eq_cons_iff.1 f1
  obtain ⟨C, R, rfl, e3, f2⟩ := List.map_eq_append_iff.1 f1
  obtain ⟨y1, R, rfl, e4, f3⟩ := List.map_eq_cons_iff.1 f2
  obtain ⟨y0, R, rfl, e5, f4⟩ := List.map_eq_cons_iff.1 f3
  obtain rfl : R = [] := List.map_eq_nil_iff.1 f4
  exact ⟨X, z, C, y1, y0, by simp, e1, e2, e3, e4, e5⟩

theorem isMk_map_U (L : List Sym) (h : ∀ x ∈ L, isU x = true) : L.map isMk = List.replicate L.length false := by
  apply List.eq_replicate_iff.2; refine ⟨by simp, fun b hb => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb; exact isMk_U x (h x hx)

/-- **One march round, the part up to `MR.f`**: mark, +4 in the field, back to the left end. -/
theorem round1 {A1 A2 A3 A5' : List Sym} (hl : Lay A1 A2 A3 A5') (K w : Nat) (hw : w + 1 < 2 ^ K)
    (U V : List Sym) (y : Sym) (hW : U ++ y :: V = Wl A1 A2 A3 (A5' ++ [sE]) (K + 2) (4 * w)) :
    ∃ Cm', LReach prog ⟨MR_mk, sL :: U, y :: V⟩ ⟨MR_f, [sL], Cm'⟩ ∧
      Cm'.map umk = Wl A1 A2 A3 (A5' ++ [sE]) (K + 2) (4 * (w + 1)) ∧
      Cm'.map isMk = List.replicate U.length false ++ true :: List.replicate V.length false := by
  have hWU := Wl_U hl (K + 2) (4 * w)
  rw [← hW] at hWU
  have hU : ∀ x ∈ U, isU x = true := fun x hx => hWU x (by simp [hx])
  have hV : ∀ x ∈ V, isU x = true := fun x hx => hWU x (by simp [hx])
  have hy : isU y = true := hWU y (by simp)
  -- mark
  obtain ⟨Y, wv, hYw⟩ : ∃ Y wv, sL :: U = Y ++ [wv] := by
    rcases List.eq_nil_or_concat (sL :: U) with h | ⟨Y, wv, h⟩
    · simp at h
    · exact ⟨Y, wv, by simpa using h⟩
  have s1 := lstepL (P := prog) (ls := Y) (x := wv) (rs := V) (mk_MR y hy)
  have r2 := toLeft (s := MR_g) wl_MRg lL_MRg (U ++ mkS y :: V) (by
    intro x hx; simp at hx
    rcases hx with hx | rfl | hx
    · exact isU_nH_nL x (hU x hx)
    · exact mkS_nL y hy
    · exact isU_nH_nL x (hV x hx)) Y (wv :: mkS y :: V) (by
      have : Y ++ wv :: mkS y :: V = (Y ++ [wv]) ++ mkS y :: V := by simp
      rw [this, ← hYw]; simp) (by simp)
  -- decomposition of the marked content
  have hCu : (U ++ mkS y :: V).map umk = A1 ++ sH :: (A2 ++ sH :: (A3 ++ sH :: (qreg (K + 2) (4 * w) ++ sH :: (A5' ++ [sE])))) := by
    simp only [List.map_append, List.map_cons, map_umk_U U hU, map_umk_U V hV, umk_mkS y hy]
    rw [hW]; rfl
  obtain ⟨P, t, hq, hq', hPU⟩ := qreg_inc K w hw
  rw [hq] at hCu
  obtain ⟨B1, h1, B2, h2, B3, h3, Fz, h4, B5, hC, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := decomp _ hCu
  obtain ⟨X, z, C, y1, y0, rfl, f1, f2, f3, f4, f5⟩ := dg_of e7
  -- walk to the field
  have t1 := toHR hw_MR0 hh_MR0 [sL] B1 (B2 ++ h2 :: (B3 ++ h3 :: (X ++ z :: C ++ [y1, y0] ++ h4 :: B5))) h1
    (nH_of e1 hl.h1) (umk_H h1 e2)
  have t2 := toHR hw_MR1 hh_MR1 ([sL] ++ B1 ++ [h1]) B2 (B3 ++ h3 :: (X ++ z :: C ++ [y1, y0] ++ h4 :: B5)) h2
    (nH_of e3 hl.h2) (umk_H h2 e4)
  have t3 := toHR hw_MR2 hh_MR2 ([sL] ++ B1 ++ [h1] ++ B2 ++ [h2]) B3 (X ++ z :: C ++ [y1, y0] ++ h4 :: B5) h3
    (nH_of e5 hl.h3) (umk_H h3 e6)
  generalize hLS : [sL] ++ B1 ++ [h1] ++ B2 ++ [h2] ++ B3 ++ [h3] = LS at t3
  have hFd : ∀ x ∈ X ++ z :: C ++ [y1, y0], isDg x = true := by
    intro x hx; simp at hx
    rcases hx with hx | rfl | hx | rfl | rfl
    · have : umk x ∈ P := by rw [← f1]; exact List.mem_map_of_mem hx
      exact umk_Dg x (hPU _ this).2
    · exact (umk_D0 _ f2).1
    · have : umk x ∈ List.replicate t sD1 := by rw [← f3]; exact List.mem_map_of_mem hx
      exact (umk_D1 _ (List.mem_replicate.1 this).2).1
    · exact (umk_D0 _ f4).1
    · exact (umk_D0 _ f5).1
  have t4 := walkRb (s := MR_h3) (g := fun x => !isHl x && nL x)
    (by intro x hx; simp at hx; exact hw_MR3 x (by simpa using hx.1) hx.2) (X ++ z :: C ++ [y1, y0]) LS (h4 :: B5)
    (by intro x hx; have := Dg_nH x (hFd x hx); simp [this.1, this.2])
  have s5 := lstepL (P := prog) (ls := LS ++ X ++ z :: C ++ [y1]) (x := y0) (rs := B5) (hh_MR3 h4 (umk_H h4 e8))
  obtain ⟨Y', w', hYw'⟩ : ∃ Y' w', LS ++ X = Y' ++ [w'] := by
    rcases List.eq_nil_or_concat (LS ++ X) with h | ⟨Y', w', h⟩
    · rw [← hLS] at h; simp at h
    · exact ⟨Y', w', by simpa using h⟩
  have r5 := incr LS X C (h4 :: B5) z y1 y0 Y' w' hYw' (umk_D0 _ f2)
    (by intro c hc; have : umk c ∈ List.replicate t sD1 := by rw [← f3]; exact List.mem_map_of_mem hc
        exact umk_D1 _ (List.mem_replicate.1 this).2)
    (umk_D0 _ f4).1 (umk_D0 _ f5).1
  have hCu' : (B1 ++ h1 :: (B2 ++ h2 :: (B3 ++ h3 :: (X ++ flp z :: C.map flp ++ [y1, y0] ++ h4 :: B5)))).map umk =
      Wl A1 A2 A3 (A5' ++ [sE]) (K + 2) (4 * (w + 1)) := by
    rw [Wl, hq']
    simp only [List.map_append, List.map_cons, List.map_map, e1, e2, e3, e4, e5, e6, e8, e9, f1, f4, f5,
      umk_flp, f2, flp_D0, List.map_nil]
    have : C.map (umk ∘ flp) = List.replicate t sD0 := by
      have hc : C.map (umk ∘ flp) = (C.map umk).map flp := by
        simp only [List.map_map]; exact List.map_congr_left (fun x _ => by simp [umk_flp])
      rw [hc, f3, List.map_replicate, flp_D1]
    rw [this]
  have hmk0 : (U ++ mkS y :: V).map isMk = List.replicate U.length false ++ true :: List.replicate V.length false := by
    simp only [List.map_append, List.map_cons, isMk_map_U U hU, isMk_map_U V hV, isMk_mkS y hy]
  refine ⟨_, ?_, hCu', ?_⟩
  · rw [hYw]
    refine LReach.step_trans s1 (r2.trans ?_)
    rw [hC]
    refine (by simpa using t1 : LReach prog _ _).trans ?_
    refine (by simpa using t2 : LReach prog _ _).trans ?_
    rw [← hLS] at t3 t4 s5 r5 hYw'
    refine (by simpa using t3 : LReach prog _ _).trans ?_
    refine (by simpa using t4 : LReach prog _ _).trans ?_
    refine LReach.step_trans (by simpa using s5) ?_
    refine (by simpa using r5 : LReach prog _ _).trans ?_
    have hall : ∀ x ∈ B1 ++ h1 :: (B2 ++ h2 :: (B3 ++ h3 :: (X ++ flp z :: C.map flp ++ [y1, y0] ++ h4 :: B5))),
        nL x = true := by
      intro x hx
      have : umk x ∈ Wl A1 A2 A3 (A5' ++ [sE]) (K + 2) (4 * (w + 1)) := by
        rw [← hCu']; exact List.mem_map_of_mem hx
      exact nL_umk x (isU_nH_nL _ (Wl_U hl _ _ _ this))
    have := toLeft wl_MRr lL_MRr _ hall Y' (w' :: flp z :: C.map flp ++ y1 :: y0 :: h4 :: B5) (by
      rw [show Y' ++ (w' :: flp z :: List.map flp C ++ y1 :: y0 :: h4 :: B5) =
          (Y' ++ [w']) ++ (flp z :: List.map flp C ++ y1 :: y0 :: h4 :: B5) by simp, ← hYw']; simp) (by simp)
    simpa using this
  · rw [← hmk0, hC]
    simp only [List.map_append, List.map_cons, List.map_map]
    have : C.map (isMk ∘ flp) = C.map isMk := List.map_congr_left (fun x _ => by simp [isMk_flp])
    rw [this, isMk_flp]


/-- **One march round**: the mark advances by one symbol, the field gains 4. -/
theorem round {A1 A2 A3 A5' : List Sym} (hl : Lay A1 A2 A3 A5') (K w : Nat) (hw : w + 1 < 2 ^ K)
    (U V : List Sym) (y : Sym) (hW : U ++ y :: V = Wl A1 A2 A3 (A5' ++ [sE]) (K + 2) (4 * w)) :
    (V ≠ [] → ∃ U' z V', LReach prog ⟨MR_mk, sL :: U, y :: V⟩ ⟨MR_mk, sL :: U', z :: V'⟩ ∧
      U' ++ z :: V' = Wl A1 A2 A3 (A5' ++ [sE]) (K + 2) (4 * (w + 1)) ∧ U'.length = U.length + 1) ∧
    (V = [] → ∃ Y x, LReach prog ⟨MR_mk, sL :: U, y :: V⟩ ⟨MR_z, Y, [x, sE]⟩ ∧
      Y ++ [x, sE] = sL :: Wl A1 A2 A3 (A5' ++ [sE]) (K + 2) (4 * (w + 1))) := by
  obtain ⟨Cm', r1, hu, hm⟩ := round1 hl K w hw U V y hW
  obtain ⟨U2, R, rfl, g1, g2⟩ := List.map_eq_append_iff.1 hm
  obtain ⟨m, V2, rfl, g3, g4⟩ := List.map_eq_cons_iff.1 g2
  have hU2 : ∀ u ∈ U2, isMk u = false := by
    intro u hu'
    have : isMk u ∈ List.replicate U.length false := by rw [← g1]; exact List.mem_map_of_mem hu'
    exact (List.mem_replicate.1 this).2
  have hV2 : ∀ u ∈ V2, isMk u = false := by
    intro u hu'
    have : isMk u ∈ List.replicate V.length false := by rw [← g4]; exact List.mem_map_of_mem hu'
    exact (List.mem_replicate.1 this).2
  have lU : U2.length = U.length := by simpa using congrArg List.length g1
  have lV : V2.length = V.length := by simpa using congrArg List.length g4
  have hW' : U2 ++ umk m :: V2 = Wl A1 A2 A3 (A5' ++ [sE]) (K + 2) (4 * (w + 1)) := by
    rw [← hu]; simp [map_umk_nMk U2 hU2, map_umk_nMk V2 hV2]
  have hUn : ∀ u ∈ U2, isMk u = false ∧ nL u = true := by
    intro u hu'
    have : umk u ∈ Wl A1 A2 A3 (A5' ++ [sE]) (K + 2) (4 * (w + 1)) := by
      rw [← hu]; exact List.mem_map_of_mem (by simp [hu'])
    exact ⟨hU2 u hu', nL_umk u (isU_nH_nL _ (Wl_U hl _ _ _ this))⟩
  obtain ⟨Pre, hPre, hEP⟩ := Wl_E hl (K + 2) (4 * (w + 1))
  refine ⟨fun hV => ?_, fun hV => ?_⟩
  · have hV2' : V2 ≠ [] := by intro h; rw [h] at lV; exact hV (List.eq_nil_of_length_eq_zero lV.symm)
    have hmE : m ≠ sEm := by
      intro h; subst h
      have hu' : umk sEm = sE := by decide
      exact hV2' (E_last (P := U2) (Q := V2) hEP (by rw [← hPre, ← hW', hu']))
    obtain ⟨z, V', rfl⟩ : ∃ z V', V2 = z :: V' := by
      cases V2 with
      | nil => exact absurd rfl hV2'
      | cons z V' => exact ⟨z, V', rfl⟩
    refine ⟨U2 ++ [umk m], z, V', ?_, by simpa using hW', by simp [lU]⟩
    exact r1.trans (by simpa using mfind U2 (z :: V') m hUn g3 hmE)
  · subst hV
    obtain rfl : V2 = [] := List.eq_nil_of_length_eq_zero lV
    have hmE : umk m = sE := by
      rw [hPre] at hW'
      have := List.append_inj_right' (show U2 ++ [umk m] = Pre ++ [sE] by simpa using hW') rfl
      simpa using this
    have hm' := umk_E m hmE g3
    subst hm'
    obtain ⟨Y, x, hYx⟩ : ∃ Y x, [sL] ++ U2 = Y ++ [x] := by
      rcases List.eq_nil_or_concat ([sL] ++ U2) with h | ⟨Y, x, h⟩
      · simp at h
      · exact ⟨Y, x, by simpa using h⟩
    refine ⟨Y, x, r1.trans (by simpa using mfindE U2 [] hUn Y x hYx), ?_⟩
    rw [← hW']
    have : Y ++ [x, sE] = (Y ++ [x]) ++ [sE] := by simp
    rw [this, ← hYx]; simp [hmE]


theorem Wl_len (A1 A2 A3 A5 : List Sym) (K v v' : Nat) : (Wl A1 A2 A3 A5 K v).length = (Wl A1 A2 A3 A5 K v').length := by
  simp [Wl, qreg_len]

/-- **The march loop**: from the mark on symbol `|U|` to `MR.z`, the field gaining 4 per remaining symbol. -/
theorem march {A1 A2 A3 A5' : List Sym} (hl : Lay A1 A2 A3 A5') (K : Nat) : ∀ k (U V : List Sym) (y : Sym) (w : Nat),
    V.length = k → w + k + 1 < 2 ^ K → U ++ y :: V = Wl A1 A2 A3 (A5' ++ [sE]) (K + 2) (4 * w) →
    ∃ Y x, LReach prog ⟨MR_mk, sL :: U, y :: V⟩ ⟨MR_z, Y, [x, sE]⟩ ∧
      Y ++ [x, sE] = sL :: Wl A1 A2 A3 (A5' ++ [sE]) (K + 2) (4 * (w + k + 1))
  | 0, U, V, y, w, hk, hw, hW => by
    obtain rfl : V = [] := List.eq_nil_of_length_eq_zero hk
    simpa using (round hl K w (by omega) U [] y hW).2 rfl
  | k + 1, U, V, y, w, hk, hw, hW => by
    have hV : V ≠ [] := by intro h; subst h; simp at hk
    obtain ⟨U', z, V', r, hW', hl'⟩ := (round hl K w (by omega) U V y hW).1 hV
    have hlen := congrArg List.length hW'
    have hlen0 := congrArg List.length hW
    rw [Wl_len A1 A2 A3 (A5' ++ [sE]) (K + 2) (4 * (w + 1)) (4 * w)] at hlen
    simp at hlen hlen0
    obtain ⟨Y, x, r2, hY⟩ := march hl K k U' V' z (w + 1) (by omega) (by omega) hW'
    refine ⟨Y, x, r.trans r2, ?_⟩
    rw [hY, show w + 1 + k + 1 = w + (k + 1) + 1 by omega]

theorem encL_42 (K w : Nat) : encL (K + 2) (4 * w + 2) = 0 :: 1 :: encL K w := by
  have a1 : (4 * w + 2) % 2 = 0 := by omega
  have a2 : (4 * w + 2) / 2 = 2 * w + 1 := by omega
  have a3 : (2 * w + 1) % 2 = 1 := by omega
  have a4 : (2 * w + 1) / 2 = w := by omega
  simp [encL, a1, a2, a3, a4]

theorem qreg_4 (K w : Nat) : qreg (K + 2) (4 * w) = (encL K w).reverse.map dg ++ [sD0, sD0] := by
  simp [qreg, encL_4, dg0']
theorem qreg_42 (K w : Nat) : qreg (K + 2) (4 * w + 2) = (encL K w).reverse.map dg ++ [sD1, sD0] := by
  simp [qreg, encL_42, dg0', dg1']

theorem gol_wl : ∀ x, nL x = true → prog.δL GOL x = .go GOL x .L := by decide

/-- **End of the march**: `+2`, the SIM head mark, then `GOL` on `L`. -/
theorem finish {A1 A2 A3' A5' : List Sym} (hl : Lay A1 A2 (sD0 :: sD0 :: A3') A5') (K w : Nat) (Y : List Sym) (x : Sym)
    (hY : Y ++ [x, sE] = sL :: Wl A1 A2 (sD0 :: sD0 :: A3') (A5' ++ [sE]) (K + 2) (4 * w)) :
    LReach prog ⟨MR_z, Y, [x, sE]⟩
      ⟨GOL, [], sL :: (A1 ++ sH :: (A2 ++ sH :: (sD0 :: sM0 :: A3' ++ sH :: (qreg (K + 2) (4 * w + 2) ++ sH :: (A5' ++ [sE])))))⟩ := by
  have hall : ∀ v, ∀ x ∈ Wl A1 A2 (sD0 :: sD0 :: A3') (A5' ++ [sE]) (K + 2) v, nL x = true :=
    fun v x hx => isU_nH_nL x (Wl_U hl _ _ x hx)
  have r1 := toLeft wl_MRz lL_MRz _ (hall _) Y [x, sE] hY (by simp)
  have nh1 : ∀ x ∈ A1, isHl x = false ∧ nL x = true := fun x hx => ⟨(hl.h1 x hx).2.1, isU_nH_nL x (hl.h1 x hx).1⟩
  have nh2 : ∀ x ∈ A2, isHl x = false ∧ nL x = true := fun x hx => ⟨(hl.h2 x hx).2.1, isU_nH_nL x (hl.h2 x hx).1⟩
  have nh3 : ∀ x ∈ sD0 :: sD0 :: A3', isHl x = false ∧ nL x = true :=
    fun x hx => ⟨(hl.h3 x hx).2.1, isU_nH_nL x (hl.h3 x hx).1⟩
  have hHl : isHl sH = true := by decide
  generalize hPq : (encL K w).reverse.map dg = Pq
  have hPd : ∀ x ∈ Pq, isDg x = true := by
    intro x hx; rw [← hPq] at hx; simp only [List.mem_map, List.mem_reverse] at hx
    obtain ⟨b, _, rfl⟩ := hx; exact dgDg b
  rw [Wl, qreg_4, hPq] at r1
  rw [qreg_42, hPq]
  generalize hR3 : (sD0 :: sD0 :: A3' : List Sym) = A3 at r1 nh3
  have t1 := toHR hw_MZ0 hh_MZ0 [sL] A1 (A2 ++ sH :: (A3 ++ sH :: (Pq ++ [sD0, sD0] ++ sH :: (A5' ++ [sE])))) sH nh1 hHl
  have t2 := toHR hw_MZ1 hh_MZ1 ([sL] ++ A1 ++ [sH]) A2 (A3 ++ sH :: (Pq ++ [sD0, sD0] ++ sH :: (A5' ++ [sE]))) sH nh2 hHl
  have t3 := toHR hw_MZ2 hh_MZ2 ([sL] ++ A1 ++ [sH] ++ A2 ++ [sH]) A3 (Pq ++ [sD0, sD0] ++ sH :: (A5' ++ [sE])) sH nh3 hHl
  generalize hLS : [sL] ++ A1 ++ [sH] ++ A2 ++ [sH] ++ A3 ++ [sH] = LS at t3
  have t4 := walkRb (s := MZ_h3) (g := fun x => !isHl x && nL x)
    (by intro x hx; simp at hx; exact hw_MZ3 x (by simpa using hx.1) hx.2) (Pq ++ [sD0, sD0]) LS (sH :: (A5' ++ [sE]))
    (by intro x hx; simp at hx
        rcases hx with hx | rfl | rfl
        · have := Dg_nH x (hPd x hx); simp [this.1, this.2]
        all_goals decide)
  have s5 := lstepL (P := prog) (ls := LS ++ Pq ++ [sD0]) (x := sD0) (rs := A5' ++ [sE]) (hh_MZ3 sH hHl)
  have s6 := lstepL (P := prog) (ls := LS ++ Pq) (x := sD0) (rs := sH :: (A5' ++ [sE])) (b0_MZ sD0 (by decide))
  obtain ⟨Y2, w2, hYw⟩ : ∃ Y2 w2, LS ++ Pq = Y2 ++ [w2] := by
    rcases List.eq_nil_or_concat (LS ++ Pq) with h | ⟨Y2, w2, h⟩
    · rw [← hLS] at h; simp at h
    · exact ⟨Y2, w2, by simpa using h⟩
  have s7 := lstepL (P := prog) (ls := Y2) (x := w2) (rs := sD0 :: sH :: (A5' ++ [sE])) b1_MZ
  have hall' : ∀ x ∈ A1 ++ sH :: (A2 ++ sH :: (A3 ++ sH :: (Pq ++ [sD1, sD0] ++ sH :: (A5' ++ [sE])))), nL x = true := by
    have := hall (4 * w + 2); rw [Wl, qreg_42, hPq] at this; rw [← hR3]; exact this
  have r8 := toLeft wl_SMa lL_SMa _ hall' Y2 (w2 :: sD1 :: sD0 :: sH :: (A5' ++ [sE])) (by
    rw [show Y2 ++ w2 :: sD1 :: sD0 :: sH :: (A5' ++ [sE]) = (Y2 ++ [w2]) ++ sD1 :: sD0 :: sH :: (A5' ++ [sE]) by simp,
      ← hYw, ← hLS]; simp) (by simp)
  have u1 := toHR hw_SM0 hh_SM0 [sL] A1 (A2 ++ sH :: (A3 ++ sH :: (Pq ++ [sD1, sD0] ++ sH :: (A5' ++ [sE])))) sH nh1 hHl
  have u2 := toHR hw_SM1 hh_SM1 ([sL] ++ A1 ++ [sH]) A2 (A3 ++ sH :: (Pq ++ [sD1, sD0] ++ sH :: (A5' ++ [sE]))) sH nh2 hHl
  rw [← hR3] at u2
  have v1 := lstepR (P := prog) (ls := [sL] ++ A1 ++ [sH] ++ A2 ++ [sH]) (rs := sD0 :: A3' ++ sH :: (Pq ++ [sD1, sD0] ++ sH :: (A5' ++ [sE]))) p0_SM
  have v2 := lstepL (P := prog) (ls := [sL] ++ A1 ++ [sH] ++ A2 ++ [sH]) (x := sD0) (rs := A3' ++ sH :: (Pq ++ [sD1, sD0] ++ sH :: (A5' ++ [sE]))) p1_SM
  have g := walkLb (s := GOL) (g := nL) gol_wl [] (A1 ++ [sH] ++ A2 ++ [sH])
    (sM0 :: A3' ++ sH :: (Pq ++ [sD1, sD0] ++ sH :: (A5' ++ [sE]))) sL sD0 (by
      intro z hz; simp at hz
      rcases hz with rfl | hz | rfl | hz | rfl
      · decide
      · exact (nh1 z hz).2
      · decide
      · exact (nh2 z hz).2
      · decide)
  subst hR3
  rw [← hLS] at t3 t4 s5 s6 hYw
  refine r1.trans ?_
  refine (by simpa using t1 : LReach prog _ _).trans ?_
  refine (by simpa using t2 : LReach prog _ _).trans ?_
  refine (by simpa using t3 : LReach prog _ _).trans ?_
  refine (by simpa using t4 : LReach prog _ _).trans ?_
  refine LReach.step_trans (by simpa using s5) ?_
  refine LReach.step_trans (by simpa using s6) ?_
  have s7' : lstep prog ⟨MZ_b1, sL :: (A1 ++ sH :: (A2 ++ sH :: (sD0 :: sD0 :: (A3' ++ sH :: Pq)))),
      sD0 :: sD0 :: sH :: (A5' ++ [sE])⟩ = some ⟨SM_a, Y2, w2 :: sD1 :: sD0 :: sH :: (A5' ++ [sE])⟩ := by
    have e : sL :: (A1 ++ sH :: (A2 ++ sH :: (sD0 :: sD0 :: (A3' ++ sH :: Pq)))) = Y2 ++ [w2] := by
      rw [← hYw]; simp
    rw [e]; exact s7
  refine LReach.step_trans s7' ?_
  refine r8.trans ?_
  refine (by simpa using u1 : LReach prog _ _).trans ?_
  refine (by simpa using u2 : LReach prog _ _).trans ?_
  refine LReach.step_trans (by simpa using v1) ?_
  refine LReach.step_trans (by simpa using v2) ?_
  simpa using g


end DLBAParity.HwDec6.Loop
