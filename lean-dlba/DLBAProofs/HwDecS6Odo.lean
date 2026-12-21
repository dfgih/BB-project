import DLBAProofs.HwDecS6March

/-!
# S6U the odometer over the table (entry 0 least significant; inside an entry: q (one-hot), then the
4-bit field d s1 s2 dir with dir least significant).
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4

theorem OD_dg : ∀ b : Fin 2, prog.δL OD4 (dg b) = .go OD3 (dg b) .R ∧ prog.δL OD3 (dg b) = .go OD2 (dg b) .R ∧
    prog.δL OD2 (dg b) = .go OD1 (dg b) .R ∧ prog.δL OD1 (dg b) = .go ODQ (dg b) .R := by decide
theorem ODQ_0 : prog.δL ODQ sD0 = .go ODQ sD0 .R := by decide
theorem ODQ_1 : prog.δL ODQ sD1 = .go ODQ2 sD0 .R := by decide
theorem ODQ2_0 : prog.δL ODQ2 sD0 = .go DONE sD1 .L := by decide
theorem ODQ2_z : ∀ z, (z = sB ∨ z = sH) → prog.δL ODQ2 z = .go WR1 z .L := by decide
theorem WR1_W : ∀ x, isDig x = true → prog.δL WR1 x = .go WR1 (id x) .L := by decide
theorem WR1_bar : ∀ x, (x = sB ∨ x = sBP) → prog.δL WR1 x = .go WR2 x .R := by decide
theorem WR_dg : ∀ b : Fin 2, prog.δL WR2 (dg b) = .go WR3 (dg b) .R ∧ prog.δL WR3 (dg b) = .go WR4 (dg b) .R ∧
    prog.δL WR4 (dg b) = .go WR5 (dg b) .R ∧ prog.δL WR5 (dg b) = .go WR6 (dg b) .R := by decide
theorem WR6_0 : prog.δL WR6 sD0 = .go INC1 sD1 .L := by decide

theorem od4 (Lp : List Sym) (a b c d : Fin 2) (rs : List Sym) :
    LReach prog ⟨OD4, Lp, dg a :: dg b :: dg c :: dg d :: rs⟩ ⟨ODQ, Lp ++ [dg a, dg b, dg c, dg d], rs⟩ := by
  have h1 := lstepR (P := prog) (ls := Lp) (rs := dg b :: dg c :: dg d :: rs) (OD_dg a).1
  have h2 := lstepR (P := prog) (ls := Lp ++ [dg a]) (rs := dg c :: dg d :: rs) (OD_dg b).2.1
  have h3 := lstepR (P := prog) (ls := Lp ++ [dg a] ++ [dg b]) (rs := dg d :: rs) (OD_dg c).2.2.1
  have h4 := lstepR (P := prog) (ls := Lp ++ [dg a] ++ [dg b] ++ [dg c]) (rs := rs) (OD_dg d).2.2.2
  have := LReach.step_trans h1 (LReach.step_trans h2 (LReach.step_trans h3 (LReach.of_step h4)))
  simpa using this

theorem wr4 (Lp : List Sym) (a b c d : Fin 2) (rs : List Sym) :
    LReach prog ⟨WR2, Lp, dg a :: dg b :: dg c :: dg d :: rs⟩ ⟨WR6, Lp ++ [dg a, dg b, dg c, dg d], rs⟩ := by
  have h1 := lstepR (P := prog) (ls := Lp) (rs := dg b :: dg c :: dg d :: rs) (WR_dg a).1
  have h2 := lstepR (P := prog) (ls := Lp ++ [dg a]) (rs := dg c :: dg d :: rs) (WR_dg b).2.1
  have h3 := lstepR (P := prog) (ls := Lp ++ [dg a] ++ [dg b]) (rs := dg d :: rs) (WR_dg c).2.2.1
  have h4 := lstepR (P := prog) (ls := Lp ++ [dg a] ++ [dg b] ++ [dg c]) (rs := rs) (WR_dg d).2.2.2
  have := LReach.step_trans h1 (LReach.step_trans h2 (LReach.step_trans h3 (LReach.of_step h4)))
  simpa using this


theorem rep0_dig (k : Nat) : ∀ x ∈ List.replicate k sD0, isDig x = true := by
  intro x hx; simp only [List.mem_replicate] at hx; rw [hx.2]; rfl

/-- `q + 1 < n`: the one-hot digit moves right; the run enters `DONE`. -/
theorem od_incq {n : Nat} (Lp : List Sym) (e : Ent n) (h : e.q.val + 1 < n) (rest : List Sym) :
    LReach prog ⟨OD4, Lp, edig e ++ rest⟩
      ⟨DONE, Lp ++ [dg e.d, dg e.s1, dg e.s2, dg e.dir] ++ List.replicate e.q.val sD0,
        sD0 :: sD1 :: List.replicate (n - 1 - (e.q.val + 1)) sD0 ++ rest⟩ := by
  have ho : oh n e.q.val = List.replicate e.q.val sD0 ++ sD1 :: sD0 :: List.replicate (n - 1 - (e.q.val + 1)) sD0 := by
    unfold oh; rw [show n - 1 - e.q.val = n - 1 - (e.q.val + 1) + 1 by omega, List.replicate_succ]
  have a1 := od4 Lp e.d e.s1 e.s2 e.dir (oh n e.q.val ++ rest)
  rw [ho] at a1
  have a2 := walkRb (g := fun x => x == sD0) (fun x hx => by simp at hx; subst hx; exact ODQ_0)
    (List.replicate e.q.val sD0) (Lp ++ [dg e.d, dg e.s1, dg e.s2, dg e.dir])
    (sD1 :: sD0 :: List.replicate (n - 1 - (e.q.val + 1)) sD0 ++ rest) (by
      intro y hy; simp only [List.mem_replicate] at hy; rw [hy.2]; rfl)
  have a3 := lstepR (P := prog) (ls := Lp ++ [dg e.d, dg e.s1, dg e.s2, dg e.dir] ++ List.replicate e.q.val sD0)
    (rs := sD0 :: List.replicate (n - 1 - (e.q.val + 1)) sD0 ++ rest) ODQ_1
  have a4 := lstepL (P := prog) (ls := Lp ++ [dg e.d, dg e.s1, dg e.s2, dg e.dir] ++ List.replicate e.q.val sD0)
    (x := sD0) (rs := List.replicate (n - 1 - (e.q.val + 1)) sD0 ++ rest) ODQ2_0
  unfold edig
  rw [ho]
  simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at a1 a2 a3 a4 ⊢
  exact a1.trans (a2.trans (LReach.step_trans a3 (LReach.of_step a4)))

/-- `q = n − 1`: the one-hot field wraps to `q = 0`; the run enters the field incrementer. -/
theorem od_wrap {n : Nat} (Lp : List Sym) (bar : Sym) (hb : bar = sB ∨ bar = sBP) (e : Ent n)
    (h : e.q.val + 1 = n) (z : Sym) (hz : z = sB ∨ z = sH) (rest : List Sym) :
    LReach prog ⟨OD4, Lp ++ [bar], edig e ++ z :: rest⟩
      ⟨INC1, Lp ++ [bar, dg e.d, dg e.s1, dg e.s2], dg e.dir :: sD1 :: List.replicate (n - 1) sD0 ++ z :: rest⟩ := by
  have ho : oh n e.q.val = List.replicate (n - 1) sD0 ++ [sD1] := by
    unfold oh; rw [show n - 1 - e.q.val = 0 by omega, show e.q.val = n - 1 by omega]; rfl
  have a1 := od4 (Lp ++ [bar]) e.d e.s1 e.s2 e.dir (oh n e.q.val ++ z :: rest)
  rw [ho] at a1
  have a2 := walkRb (g := fun x => x == sD0) (fun x hx => by simp at hx; subst hx; exact ODQ_0)
    (List.replicate (n - 1) sD0) (Lp ++ [bar] ++ [dg e.d, dg e.s1, dg e.s2, dg e.dir])
    (sD1 :: z :: rest) (by intro y hy; simp only [List.mem_replicate] at hy; rw [hy.2]; rfl)
  have a3 := lstepR (P := prog) (ls := Lp ++ [bar] ++ [dg e.d, dg e.s1, dg e.s2, dg e.dir] ++
    List.replicate (n - 1) sD0) (rs := z :: rest) ODQ_1
  have a4 := stepWalkL (f := id) (ODQ2_z z hz) Lp ([dg e.d, dg e.s1, dg e.s2, dg e.dir] ++
    List.replicate (n - 1) sD0 ++ [sD0]) bar rest (by
      intro w hw; apply WR1_W
      simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hw
      rcases hw with ((h | h | h | h) | ⟨_, h⟩) | h <;> subst h <;> first | exact dg_dig _ | rfl)
  have a5 := lstepR (P := prog) (ls := Lp) (rs := ([dg e.d, dg e.s1, dg e.s2, dg e.dir] ++
    List.replicate (n - 1) sD0 ++ [sD0]).map id ++ z :: rest) (WR1_bar bar hb)
  have hrep : List.replicate (n - 1) sD0 ++ [sD0] = sD0 :: List.replicate (n - 1) sD0 := by
    rw [← List.replicate_succ', List.replicate_succ]
  have a6 := wr4 (Lp ++ [bar]) e.d e.s1 e.s2 e.dir (sD0 :: List.replicate (n - 1) sD0 ++ z :: rest)
  have a7 := lstepL (P := prog) (ls := Lp ++ [bar] ++ [dg e.d, dg e.s1, dg e.s2]) (x := dg e.dir)
    (rs := List.replicate (n - 1) sD0 ++ z :: rest) WR6_0
  unfold edig
  rw [ho]
  simp only [List.map_id, hrep, List.append_assoc, List.cons_append, List.singleton_append,
    List.nil_append] at a1 a2 a3 a4 a5 a6 a7 ⊢
  exact a1.trans (a2.trans (LReach.step_trans a3 (a4.trans (LReach.step_trans a5 (a6.trans (LReach.of_step a7))))))

theorem INC_0 : prog.δL INC1 sD0 = .go DONE sD1 .L ∧ prog.δL INC2 sD0 = .go DONE sD1 .L ∧
    prog.δL INC3 sD0 = .go DONE sD1 .L ∧ prog.δL INC4 sD0 = .go DONE sD1 .L := by decide
theorem INC_1 : prog.δL INC1 sD1 = .go INC2 sD0 .L ∧ prog.δL INC2 sD1 = .go INC3 sD0 .L ∧
    prog.δL INC3 sD1 = .go INC4 sD0 .L ∧ prog.δL INC4 sD1 = .go CAR sD0 .R := by decide

/-- The 4-bit field `d s1 s2 dir` plus one (not all ones). -/
def inc4 (d s1 s2 dir : Fin 2) : List Sym :=
  if dir = 0 then [dg d, dg s1, dg s2, sD1] else if s2 = 0 then [dg d, dg s1, sD1, sD0]
  else if s1 = 0 then [dg d, sD1, sD0, sD0] else [sD1, sD0, sD0, sD0]

/-- The field incrementer when the field is not all ones: the run enters `DONE`. -/
theorem inc_done (L : List Sym) (bar : Sym) (d s1 s2 dir : Fin 2) (h : ¬ (d = 1 ∧ s1 = 1 ∧ s2 = 1 ∧ dir = 1))
    (rs : List Sym) :
    ∃ M y rs', LReach prog ⟨INC1, L ++ [bar, dg d, dg s1, dg s2], dg dir :: rs⟩ ⟨DONE, L ++ M, y :: rs'⟩ ∧
      L ++ M ++ y :: rs' = L ++ bar :: inc4 d s1 s2 dir ++ rs := by
  rcases fin2 dir with rfl | rfl
  · exact ⟨[bar, dg d, dg s1], dg s2, sD1 :: rs, LReach.of_step (by
      have := lstepL (P := prog) (ls := L ++ [bar, dg d, dg s1]) (x := dg s2) (rs := rs) INC_0.1
      simp only [List.append_assoc, List.cons_append, List.nil_append] at this ⊢; exact this), by simp [inc4]⟩
  rcases fin2 s2 with rfl | rfl
  · refine ⟨[bar, dg d], dg s1, sD1 :: sD0 :: rs, ?_, by simp [inc4]⟩
    have h1 := lstepL (P := prog) (ls := L ++ [bar, dg d, dg s1]) (x := dg 0) (rs := rs) INC_1.1
    have h2 := lstepL (P := prog) (ls := L ++ [bar, dg d]) (x := dg s1) (rs := sD0 :: rs) INC_0.2.1
    simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at h1 h2 ⊢
    exact LReach.step_trans h1 (LReach.of_step h2)
  rcases fin2 s1 with rfl | rfl
  · refine ⟨[bar], dg d, sD1 :: sD0 :: sD0 :: rs, ?_, by simp [inc4]⟩
    have h1 := lstepL (P := prog) (ls := L ++ [bar, dg d, dg 0]) (x := dg 1) (rs := rs) INC_1.1
    have h2 := lstepL (P := prog) (ls := L ++ [bar, dg d]) (x := dg 0) (rs := sD0 :: rs) INC_1.2.1
    have h3 := lstepL (P := prog) (ls := L ++ [bar]) (x := dg d) (rs := sD0 :: sD0 :: rs) INC_0.2.2.1
    simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at h1 h2 h3 ⊢
    exact LReach.step_trans h1 (LReach.step_trans h2 (LReach.of_step h3))
  rcases fin2 d with rfl | rfl
  · refine ⟨[], bar, sD1 :: sD0 :: sD0 :: sD0 :: rs, ?_, by simp [inc4]⟩
    have h1 := lstepL (P := prog) (ls := L ++ [bar, dg 0, dg 1]) (x := dg 1) (rs := rs) INC_1.1
    have h2 := lstepL (P := prog) (ls := L ++ [bar, dg 0]) (x := dg 1) (rs := sD0 :: rs) INC_1.2.1
    have h3 := lstepL (P := prog) (ls := L ++ [bar]) (x := dg 0) (rs := sD0 :: sD0 :: rs) INC_1.2.2.1
    have h4 := lstepL (P := prog) (ls := L) (x := bar) (rs := sD0 :: sD0 :: sD0 :: rs) INC_0.2.2.2
    simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append,
      List.append_nil] at h1 h2 h3 h4 ⊢
    exact LReach.step_trans h1 (LReach.step_trans h2 (LReach.step_trans h3 (LReach.of_step h4)))
  · exact absurd ⟨rfl, rfl, rfl, rfl⟩ h

/-- The field incrementer when the field is all ones: carry, the run enters `CAR`. -/
theorem inc_carry (L : List Sym) (bar : Sym) (rs : List Sym) :
    LReach prog ⟨INC1, L ++ [bar, dg 1, dg 1, dg 1], dg 1 :: rs⟩ ⟨CAR, L ++ [bar, sD0], sD0 :: sD0 :: sD0 :: rs⟩ := by
  have h1 := lstepL (P := prog) (ls := L ++ [bar, dg 1, dg 1]) (x := dg 1) (rs := rs) INC_1.1
  have h2 := lstepL (P := prog) (ls := L ++ [bar, dg 1]) (x := dg 1) (rs := sD0 :: rs) INC_1.2.1
  have h3 := lstepL (P := prog) (ls := L ++ [bar]) (x := dg 1) (rs := sD0 :: sD0 :: rs) INC_1.2.2.1
  have h4 := lstepR (P := prog) (ls := L ++ [bar]) (rs := sD0 :: sD0 :: sD0 :: rs) INC_1.2.2.2
  simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at h1 h2 h3 h4 ⊢
  exact LReach.step_trans h1 (LReach.step_trans h2 (LReach.step_trans h3 (LReach.of_step h4)))

theorem CAR_W : ∀ x, isDig x = true → prog.δL CAR x = .go CAR x .R := by decide
theorem CAR_B : prog.δL CAR sB = .go OD4 sB .R := by decide
theorem CAR_H : prog.δL CAR sH = .go ANS1 sH .L := by decide

/-! ## The odometer on entries -/

def inc4v (d s1 s2 dir : Fin 2) : Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
  if dir = 0 then (d, s1, s2, 1) else if s2 = 0 then (d, s1, 1, 0) else if s1 = 0 then (d, 1, 0, 0) else (1, 0, 0, 0)

theorem inc4_eq : ∀ d s1 s2 dir : Fin 2, inc4 d s1 s2 dir =
    [dg (inc4v d s1 s2 dir).1, dg (inc4v d s1 s2 dir).2.1, dg (inc4v d s1 s2 dir).2.2.1,
      dg (inc4v d s1 s2 dir).2.2.2] := by decide

def zE {n : Nat} (e : Ent n) : Ent n := ⟨0, 0, 0, 0, ⟨0, by have := e.q.isLt; omega⟩⟩

def allOne {n : Nat} (e : Ent n) : Prop := e.d = 1 ∧ e.s1 = 1 ∧ e.s2 = 1 ∧ e.dir = 1
instance {n : Nat} (e : Ent n) : Decidable (allOne e) := by unfold allOne; infer_instance

def incE {n : Nat} (e : Ent n) : Option (Ent n) :=
  if h : e.q.val + 1 < n then some ⟨e.d, e.s1, e.s2, e.dir, ⟨e.q.val + 1, h⟩⟩
  else if allOne e then none
  else some ⟨(inc4v e.d e.s1 e.s2 e.dir).1, (inc4v e.d e.s1 e.s2 e.dir).2.1, (inc4v e.d e.s1 e.s2 e.dir).2.2.1,
    (inc4v e.d e.s1 e.s2 e.dir).2.2.2, ⟨0, by have := e.q.isLt; omega⟩⟩

/-- Increment of the whole table (entry 0 least significant); `none` = overflow. -/
def incL {n : Nat} : List (Ent n) → Option (List (Ent n))
  | [] => none
  | e :: es => match incE e with
    | some e' => some (e' :: es)
    | none => (incL es).map (zE e :: ·)

theorem oh_zero (n : Nat) : oh n 0 = sD1 :: List.replicate (n - 1) sD0 := by simp [oh]

/-- One entry: either the run reaches `DONE` with the entry incremented, or (overflow of the entry) it
reaches `CAR` with the entry zeroed, before the next bar. -/
theorem od_entry {n : Nat} (Pre : List Sym) (bar : Sym) (hb : bar = sB ∨ bar = sBP) (e : Ent n)
    (z : Sym) (hz : z = sB ∨ z = sH) (rest : List Sym) :
    (∀ e', incE e = some e' → ∃ M y rs', LReach prog ⟨OD4, Pre ++ [bar], edig e ++ z :: rest⟩ ⟨DONE, Pre ++ M, y :: rs'⟩ ∧
      Pre ++ M ++ y :: rs' = Pre ++ bar :: edig e' ++ z :: rest) ∧
    (incE e = none → LReach prog ⟨OD4, Pre ++ [bar], edig e ++ z :: rest⟩
      ⟨CAR, Pre ++ [bar, sD0], sD0 :: sD0 :: sD0 :: sD1 :: List.replicate (n - 1) sD0 ++ z :: rest⟩) := by
  unfold incE
  by_cases hq : e.q.val + 1 < n
  · simp only [dif_pos hq]
    refine ⟨fun e' he' => ?_, fun h => by cases h⟩
    cases he'
    refine ⟨[bar, dg e.d, dg e.s1, dg e.s2, dg e.dir] ++ List.replicate e.q.val sD0, sD0,
      sD1 :: List.replicate (n - 1 - (e.q.val + 1)) sD0 ++ z :: rest, ?_, ?_⟩
    · have := od_incq (Pre ++ [bar]) e hq (z :: rest)
      simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at this ⊢
      exact this
    · simp only [edig, oh, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
      rw [List.replicate_succ']
      simp
  · simp only [dif_neg hq]
    have hq' : e.q.val + 1 = n := by have := e.q.isLt; omega
    have a1 := od_wrap Pre bar hb e hq' z hz rest
    by_cases ha : allOne e
    · rw [if_pos ha]
      refine ⟨fun e' h => absurd h (by simp), fun _ => ?_⟩
      have ha' : e.d = 1 ∧ e.s1 = 1 ∧ e.s2 = 1 ∧ e.dir = 1 := ha
      obtain ⟨h1, h2, h3, h4⟩ := ha'
      rw [h1, h2, h3, h4] at a1
      have a2 := inc_carry Pre bar (sD1 :: List.replicate (n - 1) sD0 ++ z :: rest)
      simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at a1 a2 ⊢
      exact a1.trans a2
    · rw [if_neg ha]
      refine ⟨fun e' he' => ?_, fun h => absurd h (by simp)⟩
      cases he'
      obtain ⟨M, y, rs', a2, e2⟩ := inc_done Pre bar e.d e.s1 e.s2 e.dir ha
        (sD1 :: List.replicate (n - 1) sD0 ++ z :: rest)
      refine ⟨M, y, rs', a1.trans a2, ?_⟩
      rw [e2, inc4_eq]
      simp [edig, oh_zero]

def rendT {n : Nat} (N : Nat) : List (Ent n) → Nat → List Sym
  | [], _ => []
  | e :: es, k => edig e ++ tblA es k 0 N 0

theorem incL_cons {n : Nat} (e : Ent n) (es : List (Ent n)) :
    incL (e :: es) = (match incE e with
      | some e' => some (e' :: es)
      | none => (incL es).map (zE e :: ·)) := rfl

theorem incL_len {n : Nat} : ∀ (es es' : List (Ent n)), incL es = some es' → es'.length = es.length
  | [], _, h => by simp [incL] at h
  | e :: es, es', h => by
    simp only [incL] at h
    split at h
    · cases h; rfl
    · cases hi : incL es with
      | none => rw [hi] at h; cases h
      | some es2 => rw [hi] at h; cases h; simp [incL_len es es2 hi]

theorem edig_zE {n : Nat} (e : Ent n) :
    edig (zE e) = sD0 :: sD0 :: sD0 :: sD0 :: sD1 :: List.replicate (n - 1) sD0 := by
  show dg 0 :: dg 0 :: dg 0 :: dg 0 :: oh n 0 = _
  rw [oh_zero]; rfl

theorem car_dig (n : Nat) : ∀ x ∈ sD0 :: sD0 :: sD0 :: sD1 :: List.replicate (n - 1) sD0, isDig x = true := by
  intro x hx; simp only [List.mem_cons, List.mem_replicate] at hx
  rcases hx with h | h | h | h | ⟨_, h⟩ <;> subst h <;> rfl

theorem tblA_cons_k {n : Nat} (N k : Nat) (e : Ent n) (es : List (Ent n)) (hk : 1 ≤ k) (hN : k < N) :
    tblA (e :: es) k 0 N 0 = sB :: edig e ++ tblA es (k + 1) 0 N 0 := by
  have a : (k == 0) = false := by simp; omega
  have b : (k == N) = false := by simp; omega
  simp [tblA, a, b, entM, edigM_zero, barS_ff]

/-- **The odometer over the rest of the table**, by induction on the entries. -/
theorem odo_ind {n : Nat} (N : Nat) (R : List Sym) : ∀ (es2 : List (Ent n)) (e : Ent n) (k : Nat)
    (Pre : List Sym) (bar : Sym), (bar = sB ∨ bar = sBP) → 1 ≤ k → k + es2.length ≤ N →
    (∀ es', incL (e :: es2) = some es' → ∃ M y rs',
      LReach prog ⟨OD4, Pre ++ [bar], edig e ++ tblA es2 k 0 N 0 ++ sH :: R⟩ ⟨DONE, Pre ++ M, y :: rs'⟩ ∧
      Pre ++ M ++ y :: rs' = Pre ++ bar :: rendT N es' k ++ sH :: R) ∧
    (incL (e :: es2) = none → ∃ M y rs',
      LReach prog ⟨OD4, Pre ++ [bar], edig e ++ tblA es2 k 0 N 0 ++ sH :: R⟩ ⟨ANS1, Pre ++ M, y :: rs'⟩ ∧
      Pre ++ M ++ y :: rs' = Pre ++ bar :: rendT N ((e :: es2).map zE) k ++ sH :: R)
  | [], e, k, Pre, bar, hb, hk, hN => by
    obtain ⟨hs, hn⟩ := od_entry Pre bar hb e sH (Or.inr rfl) R
    refine ⟨fun es' h => ?_, fun h => ?_⟩
    · simp only [incL] at h
      split at h
      · rename_i e' he; cases h
        obtain ⟨M, y, rs', a, b⟩ := hs e' he
        exact ⟨M, y, rs', by simpa [tblA] using a, by simpa [rendT, tblA] using b⟩
      · simp [incL] at h
    · simp only [incL] at h
      split at h
      · cases h
      · rename_i he
        have a1 := hn (by cases h' : incE e <;> simp_all)
        have a2 := walkRb CAR_W (sD0 :: sD0 :: sD0 :: sD1 :: List.replicate (n - 1) sD0) (Pre ++ [bar, sD0])
          (sH :: R) (car_dig n)
        obtain ⟨M', x, hM⟩ : ∃ M' x, [bar, sD0] ++ (sD0 :: sD0 :: sD0 :: sD1 :: List.replicate (n - 1) sD0) =
            M' ++ [x] := by
          rcases List.eq_nil_or_concat ([bar, sD0] ++ (sD0 :: sD0 :: sD0 :: sD1 :: List.replicate (n - 1) sD0))
            with h0 | ⟨M', x, h0⟩
          · simp at h0
          · exact ⟨M', x, by simpa using h0⟩
        have a3 := lstepL (P := prog) (ls := Pre ++ M') (x := x) (rs := R) CAR_H
        refine ⟨M', x, sH :: R, ?_, ?_⟩
        · have e1 : Pre ++ [bar, sD0] ++ (sD0 :: sD0 :: sD0 :: sD1 :: List.replicate (n - 1) sD0) = Pre ++ M' ++ [x] := by
            rw [List.append_assoc, hM, List.append_assoc]
          rw [e1] at a2
          refine (LReach.cast a1 rfl (by simp [tblA]) rfl rfl).trans (a2.trans (LReach.of_step a3))
        · have e2 := congrArg (Pre ++ · ++ sH :: R) hM
          simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at e2 ⊢
          rw [← e2]; simp [rendT, tblA, edig_zE]
  | e2 :: es3, e, k, Pre, bar, hb, hk, hN => by
    simp only [List.length_cons] at hN
    rw [tblA_cons_k N k e2 es3 hk (by omega)]
    obtain ⟨hs, hn⟩ := od_entry Pre bar hb e sB (Or.inl rfl) (edig e2 ++ tblA es3 (k + 1) 0 N 0 ++ sH :: R)
    have ih := odo_ind N R es3 e2 (k + 1) (Pre ++ [bar] ++ edig (zE e)) sB (Or.inl rfl) (by omega) (by omega)
    -- the carry path, common to both outcomes
    have carry : incE e = none → LReach prog
        ⟨OD4, Pre ++ [bar], edig e ++ sB :: (edig e2 ++ tblA es3 (k + 1) 0 N 0 ++ sH :: R)⟩
        ⟨OD4, Pre ++ [bar] ++ edig (zE e) ++ [sB], edig e2 ++ tblA es3 (k + 1) 0 N 0 ++ sH :: R⟩ := by
      intro he
      have a1 := hn he
      have a2 := walkRb CAR_W (sD0 :: sD0 :: sD0 :: sD1 :: List.replicate (n - 1) sD0) (Pre ++ [bar, sD0])
        (sB :: (edig e2 ++ tblA es3 (k + 1) 0 N 0 ++ sH :: R)) (car_dig n)
      have a3 := lstepR (P := prog) (ls := Pre ++ [bar, sD0] ++ (sD0 :: sD0 :: sD0 :: sD1 :: List.replicate (n - 1) sD0))
        (rs := edig e2 ++ tblA es3 (k + 1) 0 N 0 ++ sH :: R) CAR_B
      rw [edig_zE]
      simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at a1 a2 a3 ⊢
      exact a1.trans (a2.trans (LReach.of_step a3))
    refine ⟨fun es' h => ?_, fun h => ?_⟩
    · rw [incL_cons] at h
      split at h
      · rename_i e' he; cases h
        obtain ⟨M, y, rs', a, b⟩ := hs e' he
        refine ⟨M, y, rs', by simpa using a, ?_⟩
        rw [b]; simp [rendT, tblA_cons_k N k e2 es3 hk (by omega)]
      · rename_i he
        cases hi : incL (e2 :: es3) with
        | none => rw [hi] at h; cases h
        | some es2' =>
          rw [hi] at h; cases h
          have hz : incE e = none := by cases h' : incE e <;> simp_all
          obtain ⟨M, y, rs', a, b⟩ := ih.1 es2' hi
          refine ⟨[bar] ++ edig (zE e) ++ M, y, rs', ?_, ?_⟩
          · have := (carry hz).trans a
            simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at this ⊢
            exact this
          · have hl := incL_len _ _ hi
            obtain ⟨e2', es3', rfl⟩ : ∃ e2' es3', es2' = e2' :: es3' := by
              cases es2' with
              | nil => simp at hl
              | cons a l => exact ⟨a, l, rfl⟩
            simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at b ⊢
            rw [b]
            simp [rendT, tblA_cons_k N k e2' es3' hk (by simp at hl; omega)]
    · rw [incL_cons] at h
      split at h
      · cases h
      · rename_i he
        have hi : incL (e2 :: es3) = none := by cases h' : incL (e2 :: es3) <;> simp_all
        have hz : incE e = none := by cases h' : incE e <;> simp_all
        obtain ⟨M, y, rs', a, b⟩ := ih.2 hi
        refine ⟨[bar] ++ edig (zE e) ++ M, y, rs', ?_, ?_⟩
        · have := (carry hz).trans a
          simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at this ⊢
          exact this
        · simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at b ⊢
          rw [b]
          simp [rendT, tblA_cons_k N k (zE e2) (es3.map zE) hk (by omega)]

end DLBAParity.HwDec6.Loop

/-!
# S6U the odometer from the pass configuration: next code (→ raw restore `RR1`) or overflow
(→ answer 1: the raw machine writes `1` on the first cell and halts).
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4

theorem DONE_walk : ∀ x, notL x = true → prog.δL DONE x = .go DONE (id x) .L := by decide
theorem ANS1_walk : ∀ x, notL x = true → prog.δL ANS1 x = .go ANS1 (id x) .L := by decide
theorem DONE_L : ∀ ℓ, (ℓ = sL ∨ ℓ = sLm) → prog.δL DONE ℓ = .exit rRR1 sL := by decide
theorem ANS1_L : ∀ ℓ, (ℓ = sL ∨ ℓ = sLm) → prog.δL ANS1 ℓ = .exit rO1 sL := by decide

/-- A left walk of `s` back to `ℓ` and its exit to raw state `r` (writing `L`). -/
theorem walk_exit (s : Fin p) (r : Fin m) (hw : ∀ x, notL x = true → prog.δL s x = .go s (id x) .L)
    (he : prog.δL s sL = .exit r sL ∧ prog.δL s sLm = .exit r sL) (ℓ : Sym) (hℓ : ℓ = sL ∨ ℓ = sLm)
    (A : List (Fin 2)) (Y : List Sym) (y : Sym) (rs : List Sym) (hY : ∀ x ∈ Y ++ [y], notL x = true) :
    Reach CM (emb A ⟨s, ℓ :: Y, y :: rs⟩) ⟨ix (.raw r), A.length, A ++ encS (sL :: (Y ++ y :: rs))⟩ := by
  have a1 := lwalkL (P := prog) (s := s) (f := id) [] ℓ Y.reverse rs y (by
    intro w hw'; apply hw
    simp only [List.mem_cons, List.mem_reverse] at hw'
    rcases hw' with h | h
    · subst h; exact hY _ (by simp)
    · exact hY _ (by simp [h]))
  have hx : prog.δL s ℓ = .exit r sL := by rcases hℓ with rfl | rfl; exact he.1; exact he.2
  have a2 := lexitC (P := prog) (ls := []) (rs := (Y ++ [y]) ++ rs) hx A
  simp only [List.reverse_reverse, List.map_id, List.nil_append, List.append_assoc, List.singleton_append,
    List.cons_append] at a1 a2 ⊢
  refine (LReach.comp a1 A).trans ?_
  simpa using a2

theorem O1_0 : CM.δ (ix (.raw rO1)) (.work 0) = some (ix (.raw rO1), .work 0, .L) :=
  comp_raw prog (show prog.δR rO1 (.work 0) = some (.inr rO1, .work 0, .L) by decide)
theorem O1_1 : CM.δ (ix (.raw rO1)) (.work 1) = some (ix (.raw rO1), .work 1, .L) :=
  comp_raw prog (show prog.δR rO1 (.work 1) = some (.inr rO1, .work 1, .L) by decide)
theorem O1_l : CM.δ (ix (.raw rO1)) .lend = some (ix (.raw rOW1), .lend, .R) :=
  comp_raw prog (show prog.δR rO1 .lend = some (.inr rOW1, .lend, .R) by decide)
theorem OW1_w : ∀ a : Fin 2, CM.δ (ix (.raw rOW1)) (.work a) = some (ix (.raw rZ), .work 1, .L) := by
  intro a; rcases fin2 a with rfl | rfl
  · exact comp_raw prog (show prog.δR rOW1 (.work 0) = some (.inr rZ, .work 1, .L) by decide)
  · exact comp_raw prog (show prog.δR rOW1 (.work 1) = some (.inr rZ, .work 1, .L) by decide)

theorem O1_walk : ∀ (k : Nat) (A B : List (Fin 2)), A.length = k →
    Reach CM ⟨ix (.raw rO1), A.length, A ++ B⟩ ⟨ix (.raw rO1), 0, A ++ B⟩
  | 0, A, B, h => by simp at h; subst h; exact Reach.refl _ _
  | k + 1, A, B, h => by
    rcases List.eq_nil_or_concat A with h0 | ⟨A', x, rfl⟩
    · subst h0; simp at h
    · have hs := stepL CM A' B (show CM.δ (ix (.raw rO1)) (.work x) = some (ix (.raw rO1), .work x, .L) by
        rcases fin2 x with rfl | rfl
        · exact O1_0
        · exact O1_1)
      have ih := O1_walk k A' (x :: B) (by simp at h; omega)
      refine Reach.step_trans (by simpa using hs) ?_
      simpa using ih

/-- Output `1`: from raw `O1` on the last cell of a nonempty `A`. -/
theorem out1 (A : List (Fin 2)) (hA : A ≠ []) (B : List (Fin 2)) :
    ∃ T', Reach CM ⟨ix (.raw rO1), A.length, A ++ B⟩ ⟨ix (.raw rZ), 0, 1 :: T'⟩ ∧
      step CM ⟨ix (.raw rZ), 0, 1 :: T'⟩ = none := by
  obtain ⟨a0, A0, rfl⟩ : ∃ a0 A0, A = a0 :: A0 := by
    cases A with
    | nil => exact absurd rfl hA
    | cons a l => exact ⟨a, l, rfl⟩
  have r4 := O1_walk _ (a0 :: A0) B rfl
  have r5 := Reach.of_step (stepLend CM (a0 :: A0 ++ B) O1_l)
  have r6 := Reach.of_step (stepL CM [] (A0 ++ B) (OW1_w a0))
  refine ⟨A0 ++ B, r4.trans (r5.trans (by simpa using r6)), ?_⟩
  simp [step, read, Z_none]

theorem tail_notL (n K p0 : Nat) : ∀ x ∈ (List.replicate 1 sD0 ++ sM0 :: List.replicate n sD0 ++ sH ::
    (qreg K p0 ++ sH :: List.replicate K sD0)) ++ [sE], notL x = true := by
  intro x hx
  simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false] at hx
  rcases hx with ((⟨_, h⟩ | h | ⟨_, h⟩) | h | h | h | ⟨_, h⟩) | h
  all_goals first | (subst h; rfl) | exact dgs_notL _ x h

theorem plain_notL' : ∀ x, isPlain x = true → notL x = true := by decide

theorem rendT_notL {n : Nat} (N : Nat) (es : List (Ent n)) (k : Nat) : ∀ x ∈ rendT N es k, notL x = true := by
  intro x hx
  cases es with
  | nil => simp [rendT] at hx
  | cons e es =>
    simp only [rendT, List.mem_append] at hx
    rcases hx with h | h
    · exact plain_notL' x (edig_plain e x h)
    · exact notL_tbl _ _ _ _ _ x h

theorem W_notL {n : Nat} (N : Nat) (es : List (Ent n)) (T : List Sym) (hTL : ∀ x ∈ T ++ [sE], notL x = true) :
    ∀ x ∈ sBP :: (rendT N es 1 ++ sH :: (T ++ [sE])), notL x = true := by
  intro x hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · rfl
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact rendT_notL _ _ _ x hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · rfl
  exact hTL x hx

theorem Y_notL (n : Nat) (M : List Sym) (y : Sym) (rs' W : List Sym) (hW : M ++ y :: rs' = W)
    (hWL : ∀ x ∈ W, notL x = true) : ∀ x ∈ (List.replicate n sD1 ++ [sH] ++ M) ++ [y], notL x = true := by
  intro x hx
  simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
  rcases hx with ((⟨_, h⟩ | h) | h) | h
  · subst h; rfl
  · subst h; rfl
  · exact hWL x (by rw [← hW]; exact List.mem_append_left _ h)
  · exact hWL x (by rw [← hW, h]; simp)

/-- **The odometer, from the pass configuration.** -/
theorem odo_top {n : Nat} (es : List (Ent n)) (hne : 0 < es.length) (X : List (Fin 2)) (b p0 K u : Nat)
    (ℓ : Sym) (hℓ : ℓ = sL ∨ ℓ = sLm) :
    (∀ es', incL es = some es' → Reach CM (passCfg es hne X b p0 K u ℓ)
      ⟨ix (.raw rRR1), (rawA X b u).length, rawA X b u ++ encS (sL :: (List.replicate n sD1 ++ sH ::
        tblA es' 0 0 es.length 0 ++ sH :: (List.replicate 1 sD0 ++ sM0 :: List.replicate n sD0 ++ sH ::
          (qreg K p0 ++ sH :: List.replicate K sD0)) ++ [sE]))⟩) ∧
    (incL es = none → ∃ T', Reach CM (passCfg es hne X b p0 K u ℓ) ⟨ix (.raw rZ), 0, 1 :: T'⟩ ∧
      step CM ⟨ix (.raw rZ), 0, 1 :: T'⟩ = none) := by
  obtain ⟨e, es2, rfl⟩ : ∃ e es2, es = e :: es2 := by
    cases es with
    | nil => simp at hne
    | cons a l => exact ⟨a, l, rfl⟩
  generalize hT : (List.replicate 1 sD0 ++ sM0 :: List.replicate n sD0 ++ sH ::
    (qreg K p0 ++ sH :: List.replicate K sD0)) = T
  have hTL : ∀ x ∈ T ++ [sE], notL x = true := by rw [← hT]; exact tail_notL n K p0
  obtain ⟨h1, h2⟩ := odo_ind (e :: es2).length (T ++ [sE]) es2 e 1 (hd ℓ n) sBP (Or.inr rfl) (Nat.le_refl _)
    (by simp; omega)
  have hhd : ∀ M : List Sym, hd ℓ n ++ M = ℓ :: (List.replicate n sD1 ++ [sH] ++ M) := by intro M; simp [hd]
  have hP : passCfg (e :: es2) hne X b p0 K u ℓ = emb (rawA X b u) ⟨OD4, hd ℓ n ++ [sBP],
      edig e ++ tblA es2 1 0 (e :: es2).length 0 ++ sH :: (T ++ [sE])⟩ := by
    unfold passCfg; rw [← hT]; simp
  rw [hP, hhd]
  refine ⟨fun es' h => ?_, fun h => ?_⟩
  · obtain ⟨M, y, rs', a, bq⟩ := h1 es' h
    have bq' : M ++ y :: rs' = sBP :: (rendT (e :: es2).length es' 1 ++ sH :: (T ++ [sE])) := by
      simp only [List.append_assoc, List.cons_append] at bq; exact List.append_cancel_left bq
    have r := walk_exit DONE rRR1 DONE_walk ⟨DONE_L sL (Or.inl rfl), DONE_L sLm (Or.inr rfl)⟩ ℓ hℓ (rawA X b u)
      (List.replicate n sD1 ++ [sH] ++ M) y rs' (Y_notL n M y rs' _ bq' (W_notL _ _ T hTL))
    have ha := lift a (rawA X b u)
    simp only [hhd] at ha
    have hl := incL_len _ _ h
    obtain ⟨e', es2', rfl⟩ : ∃ e' es2', es' = e' :: es2' := by
      cases es' with
      | nil => simp at hl
      | cons a l => exact ⟨a, l, rfl⟩
    have e3 : tblA (e' :: es2') 0 0 (e :: es2).length 0 = sBP :: rendT (e :: es2).length (e' :: es2') 1 := by
      simp [tblA, rendT, entM, edigM_zero, barS_tf]
    rw [e3]
    have e4 : List.replicate n sD1 ++ [sH] ++ M ++ y :: rs' = List.replicate n sD1 ++ sH ::
        (sBP :: rendT (e :: es2).length (e' :: es2') 1) ++ sH :: (T ++ [sE]) := by
      rw [List.append_assoc, bq']; simp
    rw [e4] at r
    exact ha.trans (by simpa using r)
  · obtain ⟨M, y, rs', a, bq⟩ := h2 h
    have bq' : M ++ y :: rs' = sBP :: (rendT (e :: es2).length ((e :: es2).map zE) 1 ++ sH :: (T ++ [sE])) := by
      simp only [List.append_assoc, List.cons_append] at bq; exact List.append_cancel_left bq
    have r := walk_exit ANS1 rO1 ANS1_walk ⟨ANS1_L sL (Or.inl rfl), ANS1_L sLm (Or.inr rfl)⟩ ℓ hℓ (rawA X b u)
      (List.replicate n sD1 ++ [sH] ++ M) y rs' (Y_notL n M y rs' _ bq' (W_notL _ _ T hTL))
    have ha := lift a (rawA X b u)
    simp only [hhd] at ha
    obtain ⟨T', o1, o2⟩ := out1 (rawA X b u) (by simp [rawA])
      (encS (sL :: ((List.replicate n sD1 ++ [sH] ++ M) ++ y :: rs')))
    exact ⟨T', ha.trans (r.trans o1), o2⟩

end DLBAParity.HwDec6.Loop

/-!
# S6U raw restore of the remainder after a pass: `1^n 0 0^j 1^m  →  1^n 0 1^{j+m}`, back to `GOL`.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4

theorem RRc (r : Fin m) (c : Cell) (t : Fin p ⊕ Fin m) (c' : Cell) (d : Dir)
    (h : prog.δR r c = some (t, c', d)) : CM.δ (ix (.raw r)) c = some (ix (tgt t), c', d) := comp_raw prog h

theorem repc (a : Fin 2) : ∀ (b : Nat) (L : List (Fin 2)), a :: (List.replicate b a ++ L) = List.replicate b a ++ a :: L
  | 0, _ => rfl
  | b + 1, L => by simp [List.replicate_succ, repc a b L]

theorem restore (n : Nat) (hn : 1 ≤ n) (j m : Nat) (rest : List Sym) :
    Reach CM ⟨ix (.raw rRR1), (List.replicate n (1 : Fin 2) ++ 0 :: List.replicate j 0 ++ List.replicate m 1).length,
        List.replicate n 1 ++ 0 :: List.replicate j 0 ++ List.replicate m 1 ++ encS (sL :: rest)⟩
      (emb (List.replicate n 1 ++ 0 :: List.replicate (j + m) 1) ⟨GOL, [], sL :: rest⟩) := by
  have RR1_1 := RRc rRR1 (.work 1) (.inr rRR1) (.work 1) .L (by decide)
  have RR1_0 := RRc rRR1 (.work 0) (.inr rRR2) (.work 0) .L (by decide)
  have RR2_0 := RRc rRR2 (.work 0) (.inr rRR2) (.work 0) .L (by decide)
  have RR2_1 := RRc rRR2 (.work 1) (.inr rRR3) (.work 1) .L (by decide)
  have RR3_1 := RRc rRR3 (.work 1) (.inr rRR3) (.work 1) .L (by decide)
  have RR3_l := RRc rRR3 .lend (.inr rRR4) .lend .R (by decide)
  have RR4_1 := RRc rRR4 (.work 1) (.inr rRR4) (.work 1) .R (by decide)
  have RR4_0 := RRc rRR4 (.work 0) (.inr rRR5) (.work 0) .R (by decide)
  have RR5_0 := RRc rRR5 (.work 0) (.inr rRR5) (.work 1) .R (by decide)
  have RR5_1 := RRc rRR5 (.work 1) (.inr rRR6) (.work 1) .R (by decide)
  have RR6_1 := RRc rRR6 (.work 1) (.inr rRR6) (.work 1) .R (by decide)
  have RR6_0 := RRc rRR6 (.work 0) (.inl GOL) (.work 0) .L (by decide)
  simp only [tgt] at *
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  generalize hE : encS (sL :: rest) = E
  have hE' : E = 1 :: 0 :: 0 :: 0 :: encS rest := by rw [← hE]; simp [cd_sL]
  -- 1. RR1 over the remaining ones
  have a1 := walkL CM RR1_1 m (List.replicate (n' + 1) 1 ++ 0 :: List.replicate j 0) E
  -- 2. RR1 on the last zero
  have a2 := stepL CM (List.replicate (n' + 1) 1 ++ List.replicate j 0) (List.replicate m 1 ++ E) RR1_0
  -- 3. RR2 over the ticked zeros
  have a3 := walkL CM RR2_0 j (List.replicate (n' + 1) 1) (0 :: List.replicate m 1 ++ E)
  -- 4. RR2 on the last one of 1^n
  have a4 := stepL CM (List.replicate n' 1) (List.replicate j 0 ++ 0 :: List.replicate m 1 ++ E) RR2_1
  -- 5. RR3 to the left end
  have a5 := walkL CM RR3_1 n' [] (1 :: List.replicate j 0 ++ 0 :: List.replicate m 1 ++ E)
  have a6 := stepLend CM (List.replicate n' 1 ++ 1 :: List.replicate j 0 ++ 0 :: List.replicate m 1 ++ E) RR3_l
  -- 7. RR4 over 1^n, then the separator
  have a7 := walkR CM RR4_1 (n' + 1) [] (0 :: List.replicate j 0 ++ List.replicate m 1 ++ E)
  have a8 := stepR CM (List.replicate (n' + 1) 1) (List.replicate j 0 ++ List.replicate m 1 ++ E) RR4_0
  -- 9. RR5 turns the ticked zeros into ones
  have a9 := walkR CM RR5_0 j (List.replicate (n' + 1) 1 ++ [0]) (List.replicate m 1 ++ E)
  -- 10. RR5 on the first one, RR6 over the rest, back on the region
  rw [hE'] at a9
  have a10 := stepR CM (List.replicate (n' + 1) 1 ++ [0] ++ List.replicate j 1)
    (List.replicate m 1 ++ 0 :: 0 :: 0 :: encS rest) (show CM.δ (ix (.raw rRR5)) (.work 1) = _ from RR5_1)
  have a11 := walkR CM RR6_1 m (List.replicate (n' + 1) 1 ++ [0] ++ List.replicate j 1 ++ [1])
    (0 :: 0 :: 0 :: encS rest)
  have a12 := stepL CM (List.replicate (n' + 1) 1 ++ [0] ++ List.replicate j 1 ++ [1] ++ List.replicate m 1)
    (0 :: 0 :: encS rest) RR6_0
  have T0e : ∀ x, List.replicate (n' + 1) (1 : Fin 2) ++ 0 :: List.replicate j 0 ++ List.replicate m 1 ++ E = x →
      x = List.replicate (n' + 1) (1 : Fin 2) ++ 0 :: List.replicate j 0 ++ List.replicate m 1 ++ E := fun x h => h.symm
  refine (Reach.cast a1 (by simp <;> omega) rfl rfl rfl).trans ?_
  refine (Reach.cast (Reach.of_step a2) (by simp <;> omega) (by simp [repc]) rfl rfl).trans ?_
  refine (Reach.cast a3 (by simp <;> omega) (by simp [repc]) rfl rfl).trans ?_
  refine (Reach.cast (Reach.of_step a4) (by simp) (by simp [List.replicate_succ', repc]) rfl rfl).trans ?_
  refine (Reach.cast a5 (by simp) (by simp [List.replicate_succ', repc]) rfl rfl).trans ?_
  refine (Reach.cast (Reach.of_step a6) rfl (by simp [List.replicate_succ', repc]) rfl rfl).trans ?_
  refine (Reach.cast a7 (by simp) (by simp [List.replicate_succ', repc]) rfl rfl).trans ?_
  refine (Reach.cast (Reach.of_step a8) (by simp <;> omega) (by simp [List.replicate_succ', repc]) rfl rfl).trans ?_
  refine (Reach.cast a9 (by simp <;> omega) (by simp [List.replicate_succ', repc, hE']) rfl rfl).trans ?_
  refine (Reach.cast (Reach.of_step a10) (by simp <;> omega) (by simp [List.replicate_succ', repc]) rfl rfl).trans ?_
  refine (Reach.cast a11 (by simp <;> omega) (by simp [List.replicate_succ', repc]) rfl rfl).trans ?_
  refine Reach.cast (Reach.of_step a12) (by simp <;> omega) (by simp [List.replicate_succ', repc]) ?_ ?_
  · simp [emb] <;> omega
  · simp [emb, cd_sL, List.replicate_succ']
    have hr : ∀ L : List (Fin 2), List.replicate j 1 ++ (1 :: (List.replicate m 1 ++ L)) = List.replicate (j + m) 1 ++ 1 :: L := by
      intro L; rw [repc, ← List.append_assoc, List.replicate_append_replicate]
    simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append, hr]

end DLBAParity.HwDec6.Loop

/-!
# S6U one full pass ends: from the pass configuration, either the next code's loop head
(table incremented, simulation reset to `bbStart`, remainder restored) or answer 1 (table overflow).
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4

theorem simS_start (n : Nat) (hn : 0 < n) :
    simS 1 (List.replicate n 0) = List.replicate 1 sD0 ++ sM0 :: List.replicate n sD0 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [List.replicate_succ, simS_one]
  simp [List.map_replicate, List.replicate_succ']
  exact ⟨rfl, rfl, Or.inr rfl, rfl⟩

theorem rawA_split (N b u : Nat) : rawA (List.replicate N 1) b u =
    List.replicate N 1 ++ 0 :: List.replicate (min u b) 0 ++ List.replicate (b - u) 1 := by
  simp [rawA, List.replicate_succ]

theorem pass_next {n : Nat} (hn : 0 < n) (es es' : List (Ent n)) (hne : 0 < es.length) (h : incL es = some es')
    (N : Nat) (hN : 1 ≤ N) (b p0 K u : Nat) (ℓ : Sym) (hℓ : ℓ = sL ∨ ℓ = sLm) :
    Reach CM (passCfg es hne (List.replicate N 1) b p0 K u ℓ)
      (cfg GOL es' (List.replicate N 1) b p0 K (bbStart n hn) 0) := by
  have r1 := (odo_top es hne (List.replicate N 1) b p0 K u ℓ hℓ).1 es' h
  have r2 := restore N hN (min u b) (b - u)
    (List.replicate n sD1 ++ sH :: tblA es' 0 0 es.length 0 ++ sH :: (List.replicate 1 sD0 ++ sM0 ::
      List.replicate n sD0 ++ sH :: (qreg K p0 ++ sH :: List.replicate K sD0)) ++ [sE])
  rw [← rawA_split] at r2
  refine r1.trans (Reach.cast r2 rfl rfl ?_ ?_)
  · have : min u b + (b - u) = b := by omega
    simp only [cfg, rawA, this, Nat.zero_min, Nat.sub_zero, Nat.zero_add]
    simp [emb, List.replicate_succ]
  · have : min u b + (b - u) = b := by omega
    have hl := incL_len _ _ h
    simp only [cfg, emb, body, mL, mE, qv, bbStart, rawA, this, Nat.zero_min, Nat.sub_zero, Nat.zero_add,
      Nat.zero_le, ite_true, Nat.mul_zero, hl, simS_start n hn, qreg_zero, hd]
    simp [List.replicate_succ]

end DLBAParity.HwDec6.Loop
