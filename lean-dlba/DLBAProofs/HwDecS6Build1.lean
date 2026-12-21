import DLBAProofs.HwDecS6Ins

/-!
# S6U build, part 1: seed (raw), the seed n-loop (N grows to D1^n).
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4 DLBAParity.HwDec6.Raw DLBAParity.HwDec6.Ins

theorem rawL {r : Fin m} {s : Fin p} {c c' : Cell} {d : Dir} (h : prog.δR r c = some (.inl s, c', d)) :
    CM.δ (ix (.raw r)) c = some (ix (.g0 s), c', d) := comp_raw prog h

theorem emb_absorb (A : List (Fin 2)) (pre : List Sym) (s : Fin p) (ls rs : List Sym) :
    (emb (A ++ encS pre) ⟨s, ls, rs⟩ : Config (encSt p m).size) = emb A ⟨s, pre ++ ls, rs⟩ := by
  simp [emb]; omega

theorem cd_sEm : cd sEm = [1, 1, 1, 1] := by decide
theorem cd_sE : cd sE = [1, 1, 1, 0] := by decide
theorem cd_sD1 : cd sD1 = [0, 0, 0, 1] := by decide

theorem encS_Em : ∀ l : List Sym, (∀ x ∈ l, x = sEm) → encS l = List.replicate (4 * l.length) 1
  | [], _ => rfl
  | x :: l, h => by
    rw [h x (by simp)]
    simp only [encS_cons, cd_sEm, List.length_cons]
    rw [encS_Em l (fun y hy => h y (by simp [hy]))]
    rw [show 4 * (l.length + 1) = 4 * l.length + 1 + 1 + 1 + 1 by omega]
    simp [List.replicate_succ]

theorem nlS : NLSpec CM (RS rbNL1_s) (RS rbNL2_s) (RS rbNL3_s) (RS rbNL4_s) (RS rbNL5_s) (RS rbNL6_s)
    (ix (.g0 gN_a)) (ix (.g0 Q0_a)) := by
  refine ⟨rawR (by decide), rawR (by decide), ⟨rawR (by decide), rawR (by decide), rawR (by decide),
    rawR (by decide), rawR (by decide)⟩, rawR (by decide), rawR (by decide), rawR (by decide), rawL (by decide),
    rawR (by decide), rawL (by decide)⟩
theorem nlT : NLSpec CM (RS rbNL1_t) (RS rbNL2_t) (RS rbNL3_t) (RS rbNL4_t) (RS rbNL5_t) (RS rbNL6_t)
    (ix (.g0 TB0_a)) (ix (.g0 HH_a)) := by
  refine ⟨rawR (by decide), rawR (by decide), ⟨rawR (by decide), rawR (by decide), rawR (by decide),
    rawR (by decide), rawR (by decide)⟩, rawR (by decide), rawR (by decide), rawR (by decide), rawL (by decide),
    rawR (by decide), rawL (by decide)⟩

theorem gN_L : prog.δL gN_a sL = .go gN_e sD1 .L := by decide
theorem gN_E : prog.δL gN_e sEm = .exit rbNL1_s sL := by decide

/-- The seed body: `L D1^j E` → `L D1^(j+1) E`, four remainder ones consumed. -/
theorem bodyS (Y : List (Fin 2)) (r j : Nat) :
    Reach CM ⟨ix (.g0 gN_a), (Y ++ 0 :: List.replicate (r + 4) 1).length + 1,
        Y ++ 0 :: List.replicate (r + 4) 1 ++ encS (sL :: List.replicate j sD1 ++ [sE])⟩
      ⟨RS rbNL1_s, (Y ++ 0 :: List.replicate r 1).length,
        Y ++ 0 :: List.replicate r 1 ++ encS (sL :: List.replicate (j + 1) sD1 ++ [sE])⟩ := by
  have hA : Y ++ 0 :: List.replicate (r + 4) 1 = (Y ++ 0 :: List.replicate r 1) ++ encS [sEm] := by
    simp [cd_sEm, List.replicate_succ']
  have e0 : (⟨ix (.g0 gN_a), (Y ++ 0 :: List.replicate (r + 4) 1).length + 1,
      Y ++ 0 :: List.replicate (r + 4) 1 ++ encS (sL :: List.replicate j sD1 ++ [sE])⟩ : Config (encSt p m).size) =
      emb (Y ++ 0 :: List.replicate r 1) ⟨gN_a, [sEm], sL :: List.replicate j sD1 ++ [sE]⟩ := by
    simp only [emb, hA]; simp [cd_sEm]; omega
  rw [e0]
  have s1 := lstepL (P := prog) (ls := []) (x := sEm) (rs := List.replicate j sD1 ++ [sE]) gN_L
  have r1 := LReach.comp (LReach.of_step (by simpa using s1)) (Y ++ 0 :: List.replicate r 1)
  have r2 := lexitC (P := prog) (ls := []) (rs := sD1 :: List.replicate j sD1 ++ [sE]) gN_E (Y ++ 0 :: List.replicate r 1)
  refine r1.trans (Reach.cast r2 rfl rfl (by simp) ?_)
  simp [List.replicate_succ]

theorem cd_sL' : cd sL = [1, 0, 0, 0] := by decide

/-- **Seed** (raw): from `bS0` (input restored) to the raw n-loop with `L E` in the last eight cells. -/
theorem seed (n R : Nat) (hR : 6 ≤ R) :
    Reach CM ⟨RS rbS0, n + R + 1, Iin n R⟩
      ⟨RS rbNL1_s, (List.replicate n (1 : Fin 2) ++ 0 :: List.replicate (R - 6) 1).length,
        List.replicate n 1 ++ 0 :: List.replicate (R - 6) 1 ++ encS [sL, sE]⟩ := by
  have hI : Iin n R = (List.replicate n 1 ++ 0 :: List.replicate (R - 6) 1) ++ [1, 1, 1, 1, 1, 1, 0, 0] := by
    obtain ⟨R', rfl⟩ : ∃ R', R = R' + 6 := ⟨R - 6, by omega⟩
    simp [Iin, List.replicate_succ', Nat.add_sub_cancel]
  rw [hI]
  generalize hX : List.replicate n (1 : Fin 2) ++ 0 :: List.replicate (R - 6) 1 = X
  have hXl : X.length = n + R - 5 := by rw [← hX]; simp; omega
  have w := walkR_any CM (s := RS rbS0) (rawR (by decide)) (rawR (by decide)) [1, 0, 0] (X ++ [1, 1, 1, 1, 1])
  have e := stepRend CM (X ++ [1, 1, 1, 1, 1, 1, 0, 0]) (s := RS rbS0) (s' := RS rbS1) (rawR (by decide))
  have pre : Reach CM ⟨RS rbS0, n + R + 1, X ++ [1, 1, 1, 1, 1, 1, 0, 0]⟩
      ⟨RS rbS1, X.length + 8, X ++ [1, 1, 1, 1, 1, 1, 0, 0]⟩ := by
    have w' : Reach CM ⟨RS rbS0, n + R + 1, X ++ [1, 1, 1, 1, 1, 1, 0, 0]⟩
        ⟨RS rbS0, X.length + 9, X ++ [1, 1, 1, 1, 1, 1, 0, 0]⟩ :=
      Reach.cast w (by simp; omega) (by simp) (by simp) (by simp)
    exact w'.trans (Reach.cast (Reach.of_step e) (by simp) rfl (by simp) rfl)
  refine pre.trans ?_
  have s0 := stepL CM (X ++ [1, 1, 1, 1, 1, 1, 0]) [] (s := RS rbS1) (s' := RS rbS2) (a := 0) (b := 0) (rawR (by decide))
  refine Reach.cast (Reach.of_step s0) (by simp) (by simp) rfl rfl |>.trans ?_
  have s1 := stepL CM (X ++ [1, 1, 1, 1, 1, 1]) [0] (s := RS rbS2) (s' := RS rbS3) (a := 0) (b := 1) (rawR (by decide))
  refine Reach.cast (Reach.of_step s1) (by simp) (by simp) rfl rfl |>.trans ?_
  have s2 := stepL CM (X ++ [1, 1, 1, 1, 1]) [1, 0] (s := RS rbS3) (s' := RS rbS4) (a := 1) (b := 1) (rawR (by decide))
  refine Reach.cast (Reach.of_step s2) (by simp) (by simp) rfl rfl |>.trans ?_
  have s3 := stepL CM (X ++ [1, 1, 1, 1]) [1, 1, 0] (s := RS rbS4) (s' := RS rbS5) (a := 1) (b := 1) (rawR (by decide))
  refine Reach.cast (Reach.of_step s3) (by simp) (by simp) rfl rfl |>.trans ?_
  have s4 := stepL CM (X ++ [1, 1, 1]) [1, 1, 1, 0] (s := RS rbS5) (s' := RS rbS6) (a := 1) (b := 0) (rawR (by decide))
  refine Reach.cast (Reach.of_step s4) (by simp) (by simp) rfl rfl |>.trans ?_
  have s5 := stepL CM (X ++ [1, 1]) [0, 1, 1, 1, 0] (s := RS rbS6) (s' := RS rbS7) (a := 1) (b := 0) (rawR (by decide))
  refine Reach.cast (Reach.of_step s5) (by simp) (by simp) rfl rfl |>.trans ?_
  have s6 := stepL CM (X ++ [1]) [0, 0, 1, 1, 1, 0] (s := RS rbS7) (s' := RS rbS8) (a := 1) (b := 0) (rawR (by decide))
  refine Reach.cast (Reach.of_step s6) (by simp) (by simp) rfl rfl |>.trans ?_
  have s7 := stepL CM (X) [0, 0, 0, 1, 1, 1, 0] (s := RS rbS8) (s' := RS rbNL1_s) (a := 1) (b := 1) (rawR (by decide))
  refine Reach.cast (Reach.of_step s7) (by simp) (by simp) rfl (by simp [cd_sL', cd_sE])

/-- **Seed n-loop**: `N := D1^n`, `4n` remainder ones used; ends at `Q0.a` on `L`. -/
theorem growN (n R : Nat) (hn : 1 ≤ n) (hR : 4 * n + 6 ≤ R) :
    Reach CM ⟨RS rbNL1_s, (List.replicate n (1 : Fin 2) ++ 0 :: List.replicate (R - 6) 1).length,
        List.replicate n 1 ++ 0 :: List.replicate (R - 6) 1 ++ encS [sL, sE]⟩
      ⟨ix (.g0 Q0_a), (List.replicate n (1 : Fin 2) ++ 0 :: List.replicate (R - 6 - 4 * n) 1).length + 1,
        List.replicate n 1 ++ 0 :: List.replicate (R - 6 - 4 * n) 1 ++ encS (sL :: List.replicate n sD1 ++ [sE])⟩ := by
  have hT : ∀ j, ∃ T', encS (sL :: List.replicate j sD1 ++ [sE]) = 1 :: 0 :: T' := by
    intro j; exact ⟨_, by simp [cd_sL']; rfl⟩
  have hb : ∀ j, j < n → ∀ Y : List (Fin 2),
      Reach CM ⟨ix (.g0 gN_a), (Y ++ 0 :: List.replicate (R - 6 - 4 * j) 1).length + 1,
          Y ++ 0 :: List.replicate (R - 6 - 4 * j) 1 ++ encS (sL :: List.replicate j sD1 ++ [sE])⟩
        ⟨RS rbNL1_s, (Y ++ 0 :: List.replicate (R - 6 - 4 * (j + 1)) 1).length,
          Y ++ 0 :: List.replicate (R - 6 - 4 * (j + 1)) 1 ++ encS (sL :: List.replicate (j + 1) sD1 ++ [sE])⟩ := by
    intro j hj Y
    have e : R - 6 - 4 * j = (R - 6 - 4 * (j + 1)) + 4 := by omega
    rw [e]; exact bodyS Y _ j
  have := nloop nlS n hn (fun j => R - 6 - 4 * j) (fun j => encS (sL :: List.replicate j sD1 ++ [sE])) hT hb n 0
    (by omega)
  have h0 : hY n 0 = List.replicate n 1 := by simp [hY]
  rw [h0] at this
  simpa using this

end DLBAParity.HwDec6.Loop

/-!
# S6U build, part 2: the Q sequence, the TABLE n-loop, the H after it.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4 DLBAParity.HwDec6.Raw DLBAParity.HwDec6.Ins

theorem absorb (A : List (Fin 2)) (k : Nat) (s : Fin p) (rs : List Sym) :
    (⟨ix (.g0 s), (A ++ List.replicate (4 * k) 1).length + 1, A ++ List.replicate (4 * k) 1 ++ encS rs⟩ :
      Config (encSt p m).size) = emb A ⟨s, List.replicate k sEm, rs⟩ := by
  have h := encS_Em (List.replicate k sEm) (fun x hx => (List.mem_replicate.1 hx).2)
  simp only [List.length_replicate] at h
  simp [emb, h]

theorem tbx_N : ∀ y, isN y = true → prog.δL TBx y = .go TBx y .L := by
  intro y hy; rcases isN_cases y hy with rfl | rfl <;> decide
theorem tby_N : ∀ y, isN y = true → prog.δL TBy y = .go TBy y .L := by
  intro y hy; rcases isN_cases y hy with rfl | rfl <;> decide
theorem tbx_L : prog.δL TBx sL = .exit rbNL1_t sL := by decide
theorem tby_L : prog.δL TBy sL = .exit rbNL1_t sL := by decide
theorem isO_sE : isO sE = true := by decide
theorem isO_sH : isO sH = true := by decide
theorem isO_sB : isO sB = true := by decide

/-- Walk to `L` over `N` and exit to a raw state (the common end of the sequences). -/
theorem exitN {s : Fin p} {r : Fin m} (hN : ∀ y, isN y = true → prog.δL s y = .go s y .L)
    (hL : prog.δL s sL = .exit r sL) (A : List (Fin 2)) (n : Nat) (T : List Sym) (c : LConf p)
    (hc : atN s [] (List.replicate n sD1) T c) :
    Reach CM (emb A c) ⟨RS r, A.length, A ++ encS (sL :: List.replicate n sD1 ++ T)⟩ := by
  have r1 := LReach.comp (toLA hN [] _ T (rep_N n sD1 rfl) c hc) A
  have r2 := lexitC (P := prog) (ls := []) (rs := List.replicate n sD1 ++ T) hL A
  exact r1.trans (Reach.cast r2 rfl (by simp) rfl (by simp))

/-- **Q phase**: from `Q0.a` (after the seed loop) to the TABLE raw loop. -/
theorem phaseQ (n : Nat) (hn : 1 ≤ n) (A : List (Fin 2)) :
    Reach CM ⟨ix (.g0 Q0_a), (A ++ List.replicate (4 * (7 * n + 5)) 1).length + 1,
        A ++ List.replicate (4 * (7 * n + 5)) 1 ++ encS (sL :: List.replicate n sD1 ++ [sE])⟩
      ⟨RS rbNL1_t, A.length, A ++ encS (sL :: List.replicate n sD1 ++ seqQT n [sE])⟩ := by
  rw [absorb]
  obtain ⟨c, hc, r⟩ := seqQ' [] n hn sE [] isO_sE ⟨Q0_a, List.replicate (7 * n + 5) sEm, sL :: List.replicate n sD1 ++ [sE]⟩
    (Or.inl (by simp))
  exact (LReach.comp r A).trans (exitN tbx_N tbx_L A n _ c hc)

/-- The table content after `j` TABLE-loop rounds. -/
def tbP (n : Nat) : Nat → List Sym
  | 0 => seqQT n [sE]
  | j + 1 => seqTBT n (tbP n j)

theorem tbP_head (n : Nat) (hn : 1 ≤ n) : ∀ j, ∃ r0 rest, tbP n j = r0 :: rest ∧ isO r0 = true
  | 0 => by obtain ⟨t, ht⟩ := seqQT_head n hn [sE]; exact ⟨_, _, ht, isO_sH⟩
  | j + 1 => by
    obtain ⟨r0, rest, h, _⟩ := tbP_head n hn j
    obtain ⟨t3, h3⟩ := seqTB3T_head n hn (seqTB2T n (seqTB1T n (seqTB0T n (tbP n j))))
    exact ⟨_, _, by simp only [tbP, seqTBT]; exact h3, isO_sB⟩

theorem rep_split (Y : List (Fin 2)) (a k : Nat) :
    Y ++ 0 :: List.replicate (a + 4 * k) 1 = (Y ++ 0 :: List.replicate a 1) ++ List.replicate (4 * k) 1 := by
  rw [← List.replicate_append_replicate]; simp

/-- One TABLE-loop body. -/
theorem bodyT (n : Nat) (hn : 1 ≤ n) (Y : List (Fin 2)) (a j : Nat) :
    Reach CM ⟨ix (.g0 TB0_a), (Y ++ 0 :: List.replicate (a + 4 * (4 * n + 20)) 1).length + 1,
        Y ++ 0 :: List.replicate (a + 4 * (4 * n + 20)) 1 ++ encS (sL :: List.replicate n sD1 ++ tbP n j)⟩
      ⟨RS rbNL1_t, (Y ++ 0 :: List.replicate a 1).length,
        Y ++ 0 :: List.replicate a 1 ++ encS (sL :: List.replicate n sD1 ++ tbP n (j + 1))⟩ := by
  rw [rep_split, absorb]
  obtain ⟨r0, rest, hr, ho⟩ := tbP_head n hn j
  rw [hr]
  obtain ⟨c, hc, r⟩ := seqTB [] n hn r0 rest ho ⟨TB0_a, List.replicate (4 * n + 20) sEm, sL :: List.replicate n sD1 ++ r0 :: rest⟩
    (Or.inl (by simp))
  have := (LReach.comp r (Y ++ 0 :: List.replicate a 1)).trans (exitN tby_N tby_L (Y ++ 0 :: List.replicate a 1) n _ c hc)
  simpa [tbP, hr] using this

theorem nlT' : NLSpec CM (RS rbNL1_t) (RS rbNL2_t) (RS rbNL3_t) (RS rbNL4_t) (RS rbNL5_t) (RS rbNL6_t)
    (ix (.g0 TB0_a)) (ix (.g0 HH_a)) := nlT

/-- **TABLE n-loop**: `n` bodies, exit at `HH.a` on `L`. -/
theorem phaseTB (n : Nat) (hn : 1 ≤ n) (r : Nat) :
    Reach CM ⟨RS rbNL1_t, (List.replicate n (1 : Fin 2) ++ 0 :: List.replicate (r + n * (4 * (4 * n + 20))) 1).length,
        List.replicate n 1 ++ 0 :: List.replicate (r + n * (4 * (4 * n + 20))) 1 ++
          encS (sL :: List.replicate n sD1 ++ tbP n 0)⟩
      ⟨ix (.g0 HH_a), (List.replicate n (1 : Fin 2) ++ 0 :: List.replicate r 1).length + 1,
        List.replicate n 1 ++ 0 :: List.replicate r 1 ++ encS (sL :: List.replicate n sD1 ++ tbP n n)⟩ := by
  have hT : ∀ j, ∃ T', encS (sL :: List.replicate n sD1 ++ tbP n j) = 1 :: 0 :: T' := by
    intro j; exact ⟨_, by simp [cd_sL']; rfl⟩
  have hb : ∀ j, j < n → ∀ Y : List (Fin 2),
      Reach CM ⟨ix (.g0 TB0_a), (Y ++ 0 :: List.replicate (r + (n - j) * (4 * (4 * n + 20))) 1).length + 1,
          Y ++ 0 :: List.replicate (r + (n - j) * (4 * (4 * n + 20))) 1 ++ encS (sL :: List.replicate n sD1 ++ tbP n j)⟩
        ⟨RS rbNL1_t, (Y ++ 0 :: List.replicate (r + (n - (j + 1)) * (4 * (4 * n + 20))) 1).length,
          Y ++ 0 :: List.replicate (r + (n - (j + 1)) * (4 * (4 * n + 20))) 1 ++
            encS (sL :: List.replicate n sD1 ++ tbP n (j + 1))⟩ := by
    intro j hj Y
    have e : r + (n - j) * (4 * (4 * n + 20)) = (r + (n - (j + 1)) * (4 * (4 * n + 20))) + 4 * (4 * n + 20) := by
      obtain ⟨d, hd⟩ : ∃ d, n - j = d + 1 := ⟨n - j - 1, by omega⟩
      rw [hd, show n - (j + 1) = d by omega, Nat.succ_mul]; omega
    rw [e]; exact bodyT n hn Y _ j
  have := nloop nlT' n hn (fun j => r + (n - j) * (4 * (4 * n + 20)))
    (fun j => encS (sL :: List.replicate n sD1 ++ tbP n j)) hT hb n 0 (by omega)
  have h0 : hY n 0 = List.replicate n 1 := by simp [hY]
  rw [h0] at this
  simpa using this

end DLBAParity.HwDec6.Loop

/-!
# S6U build, part 3: normal forms of the built content, the H after the table, QFIX.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4 DLBAParity.HwDec6.Raw DLBAParity.HwDec6.Ins

theorem rep_shift (x : Sym) (k : Nat) (L : List Sym) :
    List.replicate k x ++ x :: L = x :: (List.replicate k x ++ L) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]
theorem rep_merge (x : Sym) (a b : Nat) (L : List Sym) :
    List.replicate a x ++ (List.replicate b x ++ L) = List.replicate (a + b) x ++ L := by
  rw [← List.append_assoc, List.replicate_append_replicate]

theorem seqQT_eq (n : Nat) (hn : 1 ≤ n) (L0 : List Sym) :
    seqQT n L0 = sH :: List.replicate (n + 2) sD0 ++ sH :: List.replicate (3 * n) sD0 ++
      sH :: List.replicate (3 * n) sD0 ++ L0 := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [seqQT, List.replicate_succ, rep_shift, rep_merge]
  have : n + (n + n) = 3 * n := by omega
  simp [this, Nat.mul_succ, List.replicate_succ]

/-- A built (not yet fixed) TABLE entry, and `k` of them. -/
def entB (n : Nat) : List Sym := sB :: List.replicate (n + 4) sD0
def tbl0 (n : Nat) : Nat → List Sym
  | 0 => []
  | k + 1 => entB n ++ tbl0 n k

theorem seqTBT_eq (n : Nat) (hn : 1 ≤ n) (L0 : List Sym) : seqTBT n L0 = tbl0 n 4 ++ L0 := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [seqTBT, seqTB0T, seqTB1T, seqTB2T, seqTB3T, tbl0, entB, List.replicate_succ, rep_shift]

theorem tbl0_add (n : Nat) : ∀ a b, tbl0 n (a + b) = tbl0 n a ++ tbl0 n b
  | 0, b => by simp [tbl0]
  | a + 1, b => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp [tbl0, tbl0_add n a b]

theorem tbP_eq (n : Nat) (hn : 1 ≤ n) : ∀ j, tbP n j = tbl0 n (4 * j) ++ seqQT n [sE]
  | 0 => by simp [tbP, tbl0]
  | j + 1 => by
    rw [tbP, seqTBT_eq n hn, tbP_eq n hn j, show 4 * (j + 1) = 4 + 4 * j by omega, tbl0_add]
    simp

/-! ## The H after the table (INS(H), one Em) -/

theorem HH_sc : ScanSpec (P := prog) HH_a HH_w HH_c := by constructor <;> decide
theorem HH_tl : ∀ z, isN z = true → TailSpec (P := prog) HH_c HH_v HH_e QF_a z sH := by
  intro z hz; rcases isN_cases z hz with rfl | rfl <;> constructor <;> decide

/-- **HH**: from `HH.a` (end of the TABLE loop) to `QF.a`; content `L N H TABLE Q-tail`. -/
theorem phaseHH (n : Nat) (hn : 1 ≤ n) (A : List (Fin 2)) :
    ∃ c, atN QF_a [] (List.replicate n sD1) (sH :: tbP n n) c ∧
      Reach CM ⟨ix (.g0 HH_a), (A ++ List.replicate (4 * 1) 1).length + 1,
        A ++ List.replicate (4 * 1) 1 ++ encS (sL :: List.replicate n sD1 ++ tbP n n)⟩ (emb A c) := by
  rw [absorb]
  obtain ⟨r0, rest, hr, ho⟩ := tbP_head n hn n
  rw [hr]
  obtain ⟨c, hc, r⟩ := ins1 (X := sH) HH_sc HH_tl [] n hn r0 rest ho
    ⟨HH_a, List.replicate 1 sEm, sL :: List.replicate n sD1 ++ r0 :: rest⟩ (Or.inl (by simp))
  exact ⟨c, by simpa using hc, LReach.comp r A⟩

/-! ## QFIX: first bar → BP, q-field digit 0 := 1 in every entry -/

def entF (bar : Sym) (n : Nat) : List Sym := bar :: sD0 :: sD0 :: sD0 :: sD0 :: sD1 :: List.replicate (n - 1) sD0
def tblF (n : Nat) : Nat → List Sym
  | 0 => []
  | k + 1 => entF sB n ++ tblF n k

theorem qf_D0 (k : Nat) (h1 : 1 ≤ k) (h4 : k ≤ 4) : True := trivial

/-- One entry body: `QF.1` after the bar → `QF.6` at the next symbol. -/
theorem qf_ent (n : Nat) (hn : 1 ≤ n) (ls rest : List Sym) :
    LReach prog ⟨QF_1, ls, List.replicate (n + 4) sD0 ++ rest⟩
      ⟨QF_6, ls ++ [sD0, sD0, sD0, sD0, sD1] ++ List.replicate (n - 1) sD0, rest⟩ := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e : List.replicate (n + 1 + 4) sD0 ++ rest = sD0 :: sD0 :: sD0 :: sD0 :: sD0 :: (List.replicate n sD0 ++ rest) := by
    simp [List.replicate_succ]
  rw [e]
  have s1 := lstepR (P := prog) (s := QF_1) (s' := QF_2) (ls := ls) (rs := sD0 :: sD0 :: sD0 :: sD0 :: (List.replicate n sD0 ++ rest)) (a := sD0) (b := sD0) (by decide)
  have s2 := lstepR (P := prog) (s := QF_2) (s' := QF_3) (ls := ls ++ [sD0]) (rs := sD0 :: sD0 :: sD0 :: (List.replicate n sD0 ++ rest)) (a := sD0) (b := sD0) (by decide)
  have s3 := lstepR (P := prog) (s := QF_3) (s' := QF_4) (ls := ls ++ [sD0] ++ [sD0]) (rs := sD0 :: sD0 :: (List.replicate n sD0 ++ rest)) (a := sD0) (b := sD0) (by decide)
  have s4 := lstepR (P := prog) (s := QF_4) (s' := QF_5) (ls := ls ++ [sD0] ++ [sD0] ++ [sD0]) (rs := sD0 :: (List.replicate n sD0 ++ rest)) (a := sD0) (b := sD0) (by decide)
  have s5 := lstepR (P := prog) (s := QF_5) (s' := QF_6) (ls := ls ++ [sD0] ++ [sD0] ++ [sD0] ++ [sD0]) (rs := List.replicate n sD0 ++ rest) (a := sD0) (b := sD1) (by decide)
  have w := walkRb (s := QF_6) (g := fun x => x == sD0) (by intro x hx; simp at hx; subst hx; decide)
    (List.replicate n sD0) (ls ++ [sD0] ++ [sD0] ++ [sD0] ++ [sD0] ++ [sD1]) rest (by simp)
  refine LReach.step_trans s1 (LReach.step_trans s2 (LReach.step_trans s3 (LReach.step_trans s4
    (LReach.step_trans s5 ?_))))
  simpa using w

theorem qf_loop (n : Nat) (hn : 1 ≤ n) (Q : List Sym) : ∀ k (ls : List Sym),
    LReach prog ⟨QF_6, ls, tbl0 n k ++ Q⟩ ⟨QF_6, ls ++ tblF n k, Q⟩
  | 0, ls => by simpa [tbl0, tblF] using LReach.refl prog _
  | k + 1, ls => by
    have s1 := lstepR (P := prog) (s := QF_6) (s' := QF_1) (ls := ls) (rs := List.replicate (n + 4) sD0 ++ (tbl0 n k ++ Q))
      (a := sB) (b := sB) (by decide)
    have r1 := qf_ent n hn (ls ++ [sB]) (tbl0 n k ++ Q)
    have r2 := qf_loop n hn Q k (ls ++ [sB] ++ [sD0, sD0, sD0, sD0, sD1] ++ List.replicate (n - 1) sD0)
    have e : tbl0 n (k + 1) ++ Q = sB :: (List.replicate (n + 4) sD0 ++ (tbl0 n k ++ Q)) := by simp [tbl0, entB]
    rw [e]
    refine LReach.step_trans s1 (r1.trans ?_)
    simpa [tblF, entF] using r2

/-- The fixed table: first bar `BP`, every q-field one-hot at state 0. -/
def tblQ (n : Nat) : List Sym := entF sBP n ++ tblF n (4 * n - 1)

/-- **QFIX**: from `QF.a` (after HH) to `MR.a`, the head on the last table symbol. -/
theorem phaseQF (n : Nat) (hn : 1 ≤ n) (c : LConf p)
    (hc : atN QF_a [] (List.replicate n sD1) (sH :: tbP n n) c) :
    ∃ T' x, LReach prog c ⟨MR_a, sL :: T', x :: seqQT n [sE]⟩ ∧
      T' ++ [x] = List.replicate n sD1 ++ sH :: tblQ n := by
  have hN : ∀ y, isN y = true → prog.δL QF_a y = .go QF_a y .L := by
    intro y hy; rcases isN_cases y hy with rfl | rfl <;> decide
  have r1 := toLA hN [] (List.replicate n sD1) (sH :: tbP n n) (rep_N n sD1 rfl) c hc
  have s2 := lstepR (P := prog) (s := QF_a) (s' := QF_n) (ls := []) (rs := List.replicate n sD1 ++ sH :: tbP n n)
    (a := sL) (b := sL) (by decide)
  have w3 := walkRb (s := QF_n) (g := fun x => x == sD1) (by intro x hx; simp at hx; subst hx; decide)
    (List.replicate n sD1) [sL] (sH :: tbP n n) (by intro y hy; simp [(List.mem_replicate.1 hy).2])
  have s4 := lstepR (P := prog) (s := QF_n) (s' := QF_b) (ls := [sL] ++ List.replicate n sD1) (rs := tbP n n)
    (a := sH) (b := sH) (by decide)
  obtain ⟨k, hk⟩ : ∃ k, 4 * n = k + 1 := ⟨4 * n - 1, by omega⟩
  obtain ⟨t, ht⟩ := seqQT_head n hn [sE]
  have eT : tbP n n = sB :: (List.replicate (n + 4) sD0 ++ (tbl0 n k ++ seqQT n [sE])) := by
    rw [tbP_eq n hn, hk]; simp [tbl0, entB]
  have s5 := lstepR (P := prog) (s := QF_b) (s' := QF_1) (ls := [sL] ++ List.replicate n sD1 ++ [sH])
    (rs := List.replicate (n + 4) sD0 ++ (tbl0 n k ++ (sH :: t))) (a := sB) (b := sBP) (by decide)
  have r6 := qf_ent n hn ([sL] ++ List.replicate n sD1 ++ [sH] ++ [sBP]) (tbl0 n k ++ (sH :: t))
  have r7 := qf_loop n hn ((sH :: t)) k
    ([sL] ++ List.replicate n sD1 ++ [sH] ++ [sBP] ++ [sD0, sD0, sD0, sD0, sD1] ++ List.replicate (n - 1) sD0)
  generalize hLS : [sL] ++ List.replicate n sD1 ++ [sH] ++ [sBP] ++ [sD0, sD0, sD0, sD0, sD1] ++
    List.replicate (n - 1) sD0 ++ tblF n k = LS at r7
  have hLS' : LS = sL :: (List.replicate n sD1 ++ sH :: tblQ n) := by
    rw [← hLS, tblQ, show 4 * n - 1 = k by omega]; simp [entF]
  obtain ⟨T', x, hTx⟩ : ∃ T' x, List.replicate n sD1 ++ sH :: tblQ n = T' ++ [x] := by
    rcases List.eq_nil_or_concat (List.replicate n sD1 ++ sH :: tblQ n) with h | ⟨T', x, h⟩
    · simp at h
    · exact ⟨T', x, by simpa using h⟩
  rw [hLS', hTx] at r7
  have s8 := lstepL (P := prog) (s := QF_6) (s' := MR_a) (ls := sL :: T') (x := x) (rs := t) (a := sH) (b := sH) (by decide)
  refine ⟨T', x, ?_, hTx.symm⟩
  refine r1.trans (LReach.step_trans s2 ?_)
  refine (by simpa using w3 : LReach prog _ _).trans (LReach.step_trans s4 ?_)
  rw [eT, ht]
  refine LReach.step_trans s5 ((by simpa using r6 : LReach prog _ _).trans ?_)
  refine (by simpa using r7 : LReach prog _ _).trans ?_
  exact LReach.of_step (by simpa using s8)

end DLBAParity.HwDec6.Loop
