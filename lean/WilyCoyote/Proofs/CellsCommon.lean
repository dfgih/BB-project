import WilyCoyote.Targets
/-!
# Shared lemmas for the cell-by-cell counter (WC-141, WC-143, WC-145)

Facts about `runCells`, `cellsTick` and `cellIter`: how the chain of one-cell machines
acts on a word without 0s followed by blank cells, that `cellIter` stays zero-free and
never shrinks, and the per-cell recurrences behind `signal`.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved.Cells
open WilyCoyote Sym St

/-! ### Small facts about symbols and the danger automaton -/

theorem flip_ne {x : Sym} (h : x ≠ s0) : flipSym x ≠ s0 := by
  cases x <;> simp_all [flipSym]

theorem scanMid_ne (a : Nat) {x : Sym} (h : x ≠ s0) : scanMid a x ≠ s0 := by
  rcases a with _ | _ | a <;> cases x <;> simp_all [scanMid, flipSym]

theorem scanLast_eq_mid (a : Nat) (x : Sym) (h : dangerStep a x ≠ 1) :
    scanLast a x = scanMid a x := by
  rcases a with _ | _ | a <;> cases x <;> simp_all [scanLast, scanMid, dangerStep]

theorem scanLast_ne (a : Nat) {x : Sym} (h : x ≠ s0) (hd : 3 ≤ dangerStep a x) :
    scanLast a x ≠ s0 := by
  rw [scanLast_eq_mid a x (by omega)]; exact scanMid_ne a h

theorem flip_mid_of_one (a : Nat) (x : Sym) (h : dangerStep a x = 1) :
    flipSym (scanMid a x) = s2 := by
  rcases a with _ | _ | _ | a <;> cases x <;> simp_all [scanMid, flipSym, dangerStep]

theorem dangerStep_dead (b : Nat) (x : Sym) (h : 3 ≤ b) : dangerStep b x = 3 := by
  rcases b with _ | _ | _ | b
  all_goals first | omega | (cases x <;> rfl)

theorem foldl_dead : ∀ (t : List Sym) (b : Nat), 3 ≤ b → 3 ≤ t.foldl dangerStep b
  | [], _, h => h
  | x :: t, b, h => by
    show 3 ≤ t.foldl dangerStep (dangerStep b x)
    rw [dangerStep_dead b x h]; exact foldl_dead t 3 (Nat.le_refl 3)

/-! ### One cell -/

theorem cellStep_live (a : Nat) {y : Sym} (hy : y ≠ s0) (b : Nat) (hb : dangerStep a y = b)
    (h2 : b ≤ 2) : cellStep y (.arrive a) = (flipSym (scanMid a y), .arrive b) := by
  cases y
  · exact absurd rfl hy
  all_goals
    rcases b with _ | _ | _ | b
    all_goals first | omega | simp [cellStep, hb]

theorem cellStep_dead (a : Nat) {y : Sym} (hy : y ≠ s0) (hb : 3 ≤ dangerStep a y) :
    cellStep y (.arrive a) = (flipSym (scanLast a y), .died) := by
  have h3 : dangerStep a y = 3 := by
    rcases a with _ | _ | _ | a <;> cases y <;> simp_all [dangerStep]
  cases y
  · exact absurd rfl hy
  all_goals simp [cellStep, h3]

theorem cellStep_ne (v : Sym) (s : Signal) (hv : v ≠ s0) : (cellStep v s).1 ≠ s0 := by
  cases s with
  | none => simpa [cellStep] using hv
  | halt => simpa [cellStep] using hv
  | died => cases v <;> simp_all [cellStep, flipSym]
  | make j =>
    rcases j with _ | _ | _ | _ | j <;> cases v <;> simp_all [cellStep]
  | arrive a =>
    by_cases hd : dangerStep a v ≤ 2
    · rw [cellStep_live a hv _ rfl hd]; exact flip_ne (scanMid_ne a hv)
    · rw [cellStep_dead a hv (by omega)]
      exact flip_ne (scanLast_ne a hv (by omega))

/-! ### The chain of cells -/

theorem runCells_cons (s : Signal) (v : Sym) (l : List Sym) :
    runCells s (v :: l) =
      ((cellStep v s).1 :: (runCells (cellStep v s).2 l).1,
        s :: (runCells (cellStep v s).2 l).2) := rfl

theorem runCells_none : ∀ l : List Sym,
    runCells .none l = (l, List.replicate l.length .none)
  | [] => rfl
  | v :: l => by rw [runCells_cons]; simp [cellStep, runCells_none l, List.replicate_succ]

theorem runCells_halt : ∀ l : List Sym,
    runCells .halt l = (l, List.replicate l.length .halt)
  | [] => rfl
  | v :: l => by rw [runCells_cons]; simp [cellStep, runCells_halt l, List.replicate_succ]

theorem getD_rep_none : ∀ (n i : Nat), (List.replicate n Signal.none).getD i .none = .none
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, i + 1 => by simpa [List.replicate_succ] using getD_rep_none n i

theorem getD_append_rep : ∀ (X : List Sym) (q k : Nat),
    (X ++ List.replicate q s0).getD k s0 = X.getD k s0
  | [], q, k => by
    simp only [List.nil_append, List.getD_nil]
    induction q generalizing k with
    | zero => rfl
    | succ q ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih k
  | x :: X, q, 0 => rfl
  | x :: X, q, k + 1 => by simpa using getD_append_rep X q k

theorem gcs {α : Type} (x : α) (l : List α) (i : Nat) (d : α) :
    (x :: l).getD (i + 1) d = l.getD i d := by simp

theorem getD_all_none : ∀ (l : List Signal) (i : Nat), (∀ x ∈ l, x = .none) →
    l.getD i .none = .none
  | [], _, _ => rfl
  | x :: _, 0, h => h x (by simp)
  | _ :: l, i + 1, h => getD_all_none l i (fun y hy => h y (by simp [hy]))

theorem rep4 (p : Nat) :
    List.replicate (p + 4) s0 = s0 :: s0 :: s0 :: s0 :: List.replicate p s0 := rfl

/-- The chain of cells on a word without 0s (first cell `y`, then `rest`) followed by at
least four blanks: the new values are a zero-free word `X`, no shorter than the old one,
followed by blanks; on a word that is not dangerous from automaton state `a`, `X` is
`visitAux a (y :: rest)` and no cell from index `X.length` on receives a signal. -/
theorem runWord (p : Nat) : ∀ (rest : List Sym) (a : Nat) (y : Sym), y ≠ s0 →
    (∀ z ∈ rest, z ≠ s0) →
    ∃ X q, (runCells (.arrive a) (y :: (rest ++ List.replicate (p + 4) s0))).1 =
        X ++ List.replicate q s0 ∧
      (∀ z ∈ X, z ≠ s0) ∧ rest.length + 1 ≤ X.length ∧
      (rest.foldl dangerStep (dangerStep a y) ≠ 2 → X = visitAux a (y :: rest) ∧
        ∀ i, X.length ≤ i →
          (runCells (.arrive a) (y :: (rest ++ List.replicate (p + 4) s0))).2.getD i .none
            = .none) := by
  intro rest
  induction rest with
  | nil =>
    intro a y hy _
    simp only [List.nil_append, rep4, List.foldl_nil, List.length_nil]
    rcases hb : dangerStep a y with _ | _ | _ | b
    · -- the scan ends in state 0: one new cell, 2
      rw [runCells_cons, cellStep_live a hy 0 hb (by omega)]
      refine ⟨[flipSym (scanMid a y), s2], p + 3, ?_, ?_, ?_, ?_⟩
      · simp [runCells_cons, cellStep, runCells_none, List.replicate_succ]
      · simp only [List.mem_cons, List.mem_nil_iff, or_false]
        rintro z (rfl | rfl)
        · exact flip_ne (scanMid_ne a hy)
        · decide
      · simp
      · intro _
        refine ⟨?_, ?_⟩
        · simp [visitAux, hb, scanLast_eq_mid a y (by omega)]
        · intro i hi
          simp only [runCells_cons, cellStep, runCells_none] 
          rcases i with _ | _ | i
          · simp at hi
          · simp at hi
          · (simp only [gcs]; exact getD_all_none _ _ (by simp))
    · -- the scan ends in state 1: four new cells 1 1 2 2
      rw [runCells_cons, cellStep_live a hy 1 hb (by omega)]
      refine ⟨[s2, s1, s1, s2, s2], p, ?_, ?_, ?_, ?_⟩
      · simp [runCells_cons, cellStep, runCells_none, flip_mid_of_one a y hb]
      · decide
      · simp
      · intro _
        refine ⟨by simp [visitAux, hb], ?_⟩
        intro i hi
        simp only [runCells_cons, cellStep, runCells_none]
        rcases i with _ | _ | _ | _ | _ | i
        all_goals first | (simp at hi; done) | (simp only [gcs]; exact getD_all_none _ _ (by simp))
    · -- the scan ends in state 2: the halt
      rw [runCells_cons, cellStep_live a hy 2 hb (by omega)]
      refine ⟨[flipSym (scanMid a y)], p + 4, ?_, ?_, ?_, ?_⟩
      · simp [runCells_cons, cellStep, runCells_halt, List.replicate_succ]
      · simp only [List.mem_cons, List.mem_nil_iff, or_false]
        rintro z rfl; exact flip_ne (scanMid_ne a hy)
      · simp
      · intro h; exact absurd rfl h
    · -- the scan dies on the last cell: two new cells 2 2
      rw [runCells_cons, cellStep_dead a hy (by omega)]
      refine ⟨[flipSym (scanLast a y), s2, s2], p + 2, ?_, ?_, ?_, ?_⟩
      · simp [runCells_cons, cellStep, runCells_none, List.replicate_succ]
      · simp only [List.mem_cons, List.mem_nil_iff, or_false]
        rintro z (rfl | rfl | rfl)
        · exact flip_ne (scanLast_ne a hy (by omega))
        · decide
        · decide
      · simp
      · intro _
        refine ⟨by simp [visitAux, hb], ?_⟩
        intro i hi
        simp only [runCells_cons, cellStep, runCells_none]
        rcases i with _ | _ | _ | i
        all_goals first | (simp at hi; done) | (simp only [gcs]; exact getD_all_none _ _ (by simp))
  | cons x t ih =>
    intro a y hy hz
    have hx : x ≠ s0 := hz x (by simp)
    have ht : ∀ z ∈ t, z ≠ s0 := fun z hzt => hz z (by simp [hzt])
    simp only [List.cons_append, List.foldl_cons, List.length_cons]
    by_cases hd : dangerStep a y ≤ 2
    · -- the scan passes `y` alive
      obtain ⟨X, q, h1, h2, h3, h4⟩ := ih (dangerStep a y) x hx ht
      rw [runCells_cons, cellStep_live a hy _ rfl hd]
      refine ⟨flipSym (scanMid a y) :: X, q, ?_, ?_, ?_, ?_⟩
      · simp only [List.cons_append] at h1 ⊢
        rw [h1]
      · simp only [List.mem_cons]
        rintro z (rfl | hzX)
        · exact flip_ne (scanMid_ne a hy)
        · exact h2 z hzX
      · simp only [List.length_cons] at h3 ⊢; omega
      · intro hnd
        obtain ⟨h5, h6⟩ := h4 hnd
        refine ⟨?_, ?_⟩
        · rw [h5]
          rcases hb : dangerStep a y with _ | _ | _ | b
          · simp [visitAux, hb]
          · simp [visitAux, hb]
          · simp [visitAux, hb]
          · omega
        · intro i hi
          rcases i with _ | i
          · simp at hi
          · simp only [List.length_cons] at hi
            simpa using h6 i (by omega)
    · -- the scan dies on `y`: `x` is swapped and nothing else changes
      rw [runCells_cons, cellStep_dead a hy (by omega)]
      have hd' : (cellStep x .died) = (flipSym x, .none) := by
        cases x
        · exact absurd rfl hx
        all_goals rfl
      refine ⟨flipSym (scanLast a y) :: flipSym x :: t, p + 4, ?_, ?_, ?_, ?_⟩
      · simp [runCells_cons, hd', runCells_none]
      · simp only [List.mem_cons]
        rintro z (rfl | rfl | hzt)
        · exact flip_ne (scanLast_ne a hy (by omega))
        · exact flip_ne hx
        · exact ht z hzt
      · simp
      · intro _
        refine ⟨?_, ?_⟩
        · rcases hb : dangerStep a y with _ | _ | _ | b
          all_goals first | omega | simp [visitAux, hb]
        · intro i hi
          simp only [runCells_cons, hd', runCells_none]
          rcases i with _ | _ | i
          · simp at hi
          · simp at hi
          · (simp only [gcs]; exact getD_all_none _ _ (by simp))

/-! ### Removing trailing blanks, and `cStep` -/

theorem dropWhile_rep (Y : List Sym) : ∀ q : Nat,
    (List.replicate q s0 ++ Y).dropWhile (· == s0) = Y.dropWhile (· == s0)
  | 0 => rfl
  | q + 1 => by
    rw [List.replicate_succ, List.cons_append, List.dropWhile_cons]
    simpa using dropWhile_rep Y q

theorem dropWhile_nz : ∀ Y : List Sym, (∀ z ∈ Y, z ≠ s0) → Y.dropWhile (· == s0) = Y
  | [], _ => rfl
  | z :: Y, h => by
    have hz : z ≠ s0 := h z (by simp)
    rw [List.dropWhile_cons]
    cases z
    · exact absurd rfl hz
    all_goals rfl

theorem strip_eq (X : List Sym) (q : Nat) (hX : ∀ z ∈ X, z ≠ s0) :
    ((X ++ List.replicate q s0).reverse.dropWhile (· == s0)).reverse = X := by
  rw [List.reverse_append, List.reverse_replicate, dropWhile_rep,
    dropWhile_nz _ (fun z hz => hX z (List.mem_reverse.mp hz)), List.reverse_reverse]

theorem cStep_length (X : List Sym) : (cStep X).length = X.length := by
  rcases X with _ | ⟨x, _ | ⟨b, r⟩⟩ <;> rfl

theorem cStep_nz (X : List Sym) (h : ∀ z ∈ X, z ≠ s0) : ∀ z ∈ cStep X, z ≠ s0 := by
  rcases X with _ | ⟨x, _ | ⟨b, r⟩⟩
  · exact h
  · exact h
  · have hb : b ≠ s0 := h b (by simp)
    intro z hz
    simp only [cStep, List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · decide
    · exact flip_ne hb
    · exact h z (by simp [hz])

theorem cStep_getD (X : List Sym) (k : Nat) (hk : 2 ≤ k) : (cStep X).getD k s0 = X.getD k s0 := by
  rcases X with _ | ⟨x, _ | ⟨b, r⟩⟩
  · rfl
  · rfl
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    simp [cStep]

/-! ### One tick on a word without 0s -/

/-- `w` is a good word: no 0s and at least one cell. -/
def Good (w : List Sym) : Prop := (∀ z ∈ w, z ≠ s0) ∧ w ≠ []

theorem padded_eq (y : Sym) (rest : List Sym) :
    padded (y :: rest) = y :: (rest ++ List.replicate (0 + 4) s0) := rfl

theorem tick_facts (w : List Sym) (hw : Good w) :
    ∃ X q, (runCells (.arrive 0) (padded w)).1 = X ++ List.replicate q s0 ∧
      (∀ z ∈ X, z ≠ s0) ∧ w.length ≤ X.length ∧ cellsTick w = cStep X ∧
      (¬ Dangerous w → X = visitAux 0 w ∧
        ∀ i, X.length ≤ i → (runCells (.arrive 0) (padded w)).2.getD i .none = .none) := by
  obtain ⟨hz, hne⟩ := hw
  obtain ⟨y, rest, rfl⟩ : ∃ y rest, w = y :: rest := by
    cases w with
    | nil => exact absurd rfl hne
    | cons y rest => exact ⟨y, rest, rfl⟩
  obtain ⟨X, q, h1, h2, h3, h4⟩ :=
    runWord 0 rest 0 y (hz y (by simp)) (fun z hzr => hz z (by simp [hzr]))
  rw [padded_eq]
  refine ⟨X, q, h1, h2, by simpa using h3, ?_, fun hnd => h4 hnd⟩
  show cStep ((((runCells (.arrive 0) (padded (y :: rest))).1).reverse.dropWhile
    (· == s0)).reverse) = cStep X
  rw [padded_eq, h1, strip_eq X q h2]

theorem good_tick (w : List Sym) (hw : Good w) :
    Good (cellsTick w) ∧ w.length ≤ (cellsTick w).length := by
  obtain ⟨X, q, _, h2, h3, h4, _⟩ := tick_facts w hw
  rw [h4, cStep_length]
  refine ⟨⟨cStep_nz X h2, ?_⟩, h3⟩
  intro h
  have := congrArg List.length h
  rw [cStep_length] at this
  have : w.length ≠ 0 := by
    intro h0; exact hw.2 (List.eq_nil_of_length_eq_zero h0)
  simp_all

theorem cellIter_good : ∀ n, Good (cellIter n) ∧ 3 ≤ (cellIter n).length
  | 0 => ⟨⟨by decide, by decide⟩, by decide⟩
  | n + 1 => by
    obtain ⟨hg, hl⟩ := cellIter_good n
    obtain ⟨hg', hl'⟩ := good_tick _ hg
    exact ⟨hg', by show 3 ≤ (cellsTick (cellIter n)).length; omega⟩

theorem cellIter_mono {m n : Nat} (h : m ≤ n) : (cellIter m).length ≤ (cellIter n).length := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact Nat.le_trans (ih (by omega)) (good_tick _ (cellIter_good n).1).2
    · rw [h]; exact Nat.le_refl _

/-! ### Cells one at a time -/

theorem runCells_getD1 : ∀ (l : List Sym) (s : Signal) (k : Nat),
    (runCells s l).1.getD k s0 = (cellStep (l.getD k s0) ((runCells s l).2.getD k .none)).1
  | [], _, _ => rfl
  | _ :: _, _, 0 => rfl
  | v :: l, s, k + 1 => by
    rw [runCells_cons]; simp only [gcs]; exact runCells_getD1 l _ k

theorem runCells_getD2 : ∀ (l : List Sym) (s : Signal) (k : Nat),
    (runCells s l).2.getD (k + 1) .none =
      if k + 1 < l.length then (cellStep (l.getD k s0) ((runCells s l).2.getD k .none)).2
      else .none
  | [], _, _ => rfl
  | [v], s, 0 => rfl
  | v :: v' :: l, s, 0 => by
    rw [runCells_cons, runCells_cons]; simp
  | v :: l, s, k + 1 => by
    rw [runCells_cons]; simp only [gcs, List.length_cons]
    rw [runCells_getD2 l _ k]
    by_cases h : k + 1 < l.length
    · simp [h, show k + 1 + 1 < l.length + 1 by omega]
    · simp [h, show ¬ (k + 1 + 1 < l.length + 1) by omega]

end WilyCoyote.Solved.Cells
