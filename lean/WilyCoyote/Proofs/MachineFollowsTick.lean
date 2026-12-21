import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.LeftRegionAlternates
import WilyCoyote.Proofs.LeftEndMono
import WilyCoyote.Proofs.RightEndMono
import WilyCoyote.Proofs.CRunsShort
import WilyCoyote.Proofs.EntryWordsZeroFree
import WilyCoyote.Proofs.ScanReach
import WilyCoyote.Proofs.VisitWordCorrect
import WilyCoyote.Proofs.VisitWordShape
import WilyCoyote.Proofs.BVisitDeterministic
import WilyCoyote.Proofs.RunFrameBack
import WilyCoyote.Proofs.ReachableAt
import WilyCoyote.Proofs.MachineFollowsTickFromParts

/-!
# WC-135 `ExitInA`

Every step from cell 1 to cell 0 lands in state A.

The proof establishes a joint strong induction on step index `n`:
1. Every `1 -> 0` exit at step `n -> n + 1` lands in state `A`.
2. Every `0 -> 1` entry at step `n -> n + 1` (for `6 ≤ n + 1`) enters either in
   state `B` reading `s1`, or in state `C` reading `s2` with a nonzero cell to its right.

Part (1) follows immediately from `CRunsShort` and part (2) at `n - 1`.
Part (2) follows from the positioned left-trip lemma `trip_from_A` (built from
`LeftRegionInvariant`, positioned `ShiftSweepLeft`, and positioned `AWalkRight`),
together with `ScanReach`, `VisitWordCorrect`, `BVisitDeterministic`, `VisitWordShape`,
`EntryWordsZeroFree`, and `runP_three_cVisit`.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

private theorem eia_runP_add (m n : Nat) (x : Config × Int) :
    runP (m + n) x = (runP m x).bind (runP n) := by
  induction m generalizing x with
  | zero => simp [runP]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [runP]
    cases h : stepP x with
    | none => simp
    | some y => simpa [h] using ih y

/-! ### Positioned sweep-left and walk-right helpers -/

private theorem eia_twoOne_snoc (n : Nat) : twoOne n ++ [s2, s1] = twoOne (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show s2 :: s1 :: (twoOne n ++ [s2, s1]) = s2 :: s1 :: twoOne (n + 1)
    rw [ih]

private theorem eia_oneTwo_snoc (n : Nat) : oneTwo n ++ [s1, s2] = oneTwo (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show s1 :: s2 :: (oneTwo n ++ [s1, s2]) = s1 :: s2 :: oneTwo (n + 1)
    rw [ih]

private theorem eia_s2_cons_oneTwo (n : Nat) : s2 :: oneTwo n = twoOne n ++ [s2] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show s2 :: s1 :: (s2 :: oneTwo n) = s2 :: s1 :: (twoOne n ++ [s2])
    rw [ih]

private theorem sweep_left_pos :
    ∀ (t : Nat) (R : List Sym) (p : Int), p ≤ 0 →
      runP (2 * t) (⟨A, twoOne t, s1, R⟩, p) =
        some (⟨A, [], s1, oneTwo t ++ R⟩, p - 2 * (t : Int)) ∧
      (∀ j ≤ 2 * t, ∀ f q, runP j (⟨A, twoOne t, s1, R⟩, p) = some (f, q) → q ≤ 0) := by
  intro t
  induction t with
  | zero =>
    intro R p hp
    refine ⟨by simp [runP, twoOne, oneTwo], ?_⟩
    intro j hj f q hrun
    have hj0 : j = 0 := by omega
    subst hj0; simp [runP] at hrun; rcases hrun with ⟨_, rfl⟩; exact hp
  | succ t ih =>
    intro R p hp
    have h2 : runP 2 (⟨A, twoOne (t + 1), s1, R⟩, p) =
        some (⟨A, twoOne t, s1, s1 :: s2 :: R⟩, p - 2) := by
      simp [runP, stepP, coyote, move, twoOne]; omega
    have hstep1 : runP 1 (⟨A, twoOne (t + 1), s1, R⟩, p) =
        some (⟨A, s1 :: twoOne t, s2, s2 :: R⟩, p - 1) := by
      simp [runP, stepP, coyote, move, twoOne]
    have htail := ih (s1 :: s2 :: R) (p - 2) (by omega)
    have hsplit : 2 * (t + 1) = 2 + 2 * t := by omega
    have hfinal_r : oneTwo t ++ (s1 :: s2 :: R) = oneTwo (t + 1) ++ R := by
      rw [show (s1 :: s2 :: R) = [s1, s2] ++ R from rfl, ← List.append_assoc, eia_oneTwo_snoc]
    constructor
    · rw [hsplit, eia_runP_add, h2]
      simp only [Option.bind_some, htail.1, hfinal_r]
      congr 2; omega
    · intro j hj f q hrun
      by_cases hj0 : j = 0
      · subst hj0; simp [runP] at hrun; rcases hrun with ⟨_, rfl⟩; exact hp
      · by_cases hj1 : j = 1
        · subst hj1; rw [hstep1] at hrun; injection hrun with heq; cases heq; omega
        · have hjeq : j = 2 + (j - 2) := by omega
          rw [hjeq, eia_runP_add, h2] at hrun
          simp only [Option.bind_some] at hrun
          exact htail.2 (j - 2) (by omega) f q hrun

private theorem walk_right_pos :
    ∀ (t : Nat) (L R : List Sym) (p : Int), p + 2 * (t : Int) ≤ 0 →
      runP (4 * t) (⟨A, L, s0, twoOne t ++ R⟩, p) =
        some (⟨A, twoOne t ++ L, s0, R⟩, p + 2 * (t : Int)) ∧
      (∀ j ≤ 4 * t, ∀ f q, runP j (⟨A, L, s0, twoOne t ++ R⟩, p) = some (f, q) → q ≤ 0) := by
  intro t
  induction t with
  | zero =>
    intro L R p hp
    refine ⟨by simp [runP, twoOne], ?_⟩
    intro j hj f q hrun
    have hj0 : j = 0 := by omega
    subst hj0; simp [runP] at hrun; rcases hrun with ⟨_, rfl⟩; omega
  | succ t ih =>
    intro L R p hp
    have h4 : runP 4 (⟨A, L, s0, twoOne (t + 1) ++ R⟩, p) =
        some (⟨A, s2 :: s1 :: L, s0, twoOne t ++ R⟩, p + 2) := by
      simp [runP, stepP, coyote, move, twoOne]; omega
    have h1 : runP 1 (⟨A, L, s0, twoOne (t + 1) ++ R⟩, p) =
        some (⟨B, s1 :: L, s2, s1 :: (twoOne t ++ R)⟩, p + 1) := by
      simp [runP, stepP, coyote, move, twoOne]
    have h2 : runP 2 (⟨A, L, s0, twoOne (t + 1) ++ R⟩, p) =
        some (⟨C, s2 :: s1 :: L, s1, twoOne t ++ R⟩, p + 2) := by
      simp [runP, stepP, coyote, move, twoOne]; omega
    have h3 : runP 3 (⟨A, L, s0, twoOne (t + 1) ++ R⟩, p) =
        some (⟨C, s1 :: L, s2, s0 :: (twoOne t ++ R)⟩, p + 1) := by
      simp [runP, stepP, coyote, move, twoOne]
    have htail := ih (s2 :: s1 :: L) R (p + 2) (by omega)
    have hsplit : 4 * (t + 1) = 4 + 4 * t := by omega
    have hfinal_l : twoOne t ++ (s2 :: s1 :: L) = twoOne (t + 1) ++ L := by
      rw [show (s2 :: s1 :: L) = [s2, s1] ++ L from rfl, ← List.append_assoc, eia_twoOne_snoc]
    constructor
    · rw [hsplit, eia_runP_add, h4]
      simp only [Option.bind_some, htail.1, hfinal_l]
      congr 2; omega
    · intro j hj f q hrun
      by_cases hj0 : j = 0
      · subst hj0; simp [runP] at hrun; rcases hrun with ⟨_, rfl⟩; omega
      · by_cases hj1 : j = 1
        · subst hj1; rw [h1] at hrun; injection hrun with heq; cases heq; omega
        · by_cases hj2 : j = 2
          · subst hj2; rw [h2] at hrun; injection hrun with heq; cases heq; omega
          · by_cases hj3 : j = 3
            · subst hj3; rw [h3] at hrun; injection hrun with heq; cases heq; omega
            · have hjeq : j = 4 + (j - 4) := by omega
              rw [hjeq, eia_runP_add, h4] at hrun
              simp only [Option.bind_some] at hrun
              exact htail.2 (j - 4) (by omega) f q hrun

private theorem list_eq_twoOne_of_alt :
    ∀ (t : Nat) (l : List Sym),
      l.length = 2 * t →
      (∀ i, i < l.length → l.getD i s0 = if (l.length - 1 - i) % 2 = 0 then s1 else s2) →
      l = twoOne t := by
  intro t
  induction t with
  | zero =>
    intro l hlen _
    cases l with
    | nil => rfl
    | cons => simp at hlen
  | succ t ih =>
    intro l hlen halt
    cases l with
    | nil => simp at hlen
    | cons a l1 =>
      cases l1 with
      | nil => simp at hlen; omega
      | cons b rest =>
        have hlen' : rest.length = 2 * t := by simp at hlen; omega
        have ha := halt 0 (by simp)
        have hb := halt 1 (by simp)
        simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons] at ha hb
        have ha' : a = s2 := by
          have hmoda : (rest.length + 1) % 2 ≠ 0 := by omega
          simpa [hmoda] using ha
        have hb' : b = s1 := by
          have hmodb : rest.length % 2 = 0 := by omega
          simpa [hmodb] using hb
        subst ha'; subst hb'
        have hrest : rest = twoOne t := ih rest hlen' (by
          intro i hi
          have h := halt (i + 2) (by simp; omega)
          simp only [List.getD_cons_succ, List.length_cons] at h
          have heq : rest.length - (i + 1) = rest.length - 1 - i := by omega
          simpa [heq] using h)
        rw [hrest]; rfl

private theorem list_eq_s1_twoOne_of_alt (t : Nat) (l : List Sym)
    (hlen : l.length = 2 * t + 1)
    (halt : ∀ i, i < l.length → l.getD i s0 = if (l.length - 1 - i) % 2 = 0 then s1 else s2) :
    l = s1 :: twoOne t := by
  cases l with
  | nil => simp at hlen
  | cons a rest =>
    have hlen' : rest.length = 2 * t := by simp at hlen; omega
    have ha := halt 0 (by simp)
    simp only [List.getD_cons_zero, List.length_cons] at ha
    have ha' : a = s1 := by
      have hmoda : rest.length % 2 = 0 := by omega
      simpa [hmoda] using ha
    subst ha'
    have hrest : rest = twoOne t := list_eq_twoOne_of_alt t rest hlen' (by
      intro i hi
      have h := halt (i + 1) (by simp; omega)
      simp only [List.getD_cons_succ, List.length_cons] at h
      have heq : rest.length - (i + 1) = rest.length - 1 - i := by omega
      simpa [heq] using h)
    rw [hrest]

private theorem trip_from_A (k : Nat) (c : Config)
    (hc : At k c 0) (hA : c.state = A)
    (hhead : c.head = s1 ∨ c.head = s2) (hR : c.right ≠ []) :
    ∃ m e c', k ≤ m ∧ At m e 0 ∧ At (m + 1) c' 1 ∧
      (∀ j f q, k ≤ j → j ≤ m → At j f q → q ≤ 0) ∧
      c'.head :: c'.right = c.right ∧
      ((c.head = s1 ∧ c'.state = C) ∨ (c.head = s2 ∧ c'.state = B)) := by
  have hInv := LeftRegionInvariant k c 0 hc
  have hAlt : ∀ i, i < c.left.length →
      c.left.getD i s0 = if (c.left.length - 1 - i) % 2 = 0 then s1 else s2 := by
    intro i hi; exact hInv.1 i hi (by omega)
  have hPar := hInv.2.1 (by omega)
  cases hR_eq : c.right with
  | nil => contradiction
  | cons rx rxs =>
    rcases hhead with hs1 | hs2
    · have heven : c.left.length % 2 = 0 := hPar.2.1 hA hs1
      obtain ⟨t, ht⟩ : ∃ t, c.left.length = 2 * t := ⟨c.left.length / 2, by omega⟩
      have hleft : c.left = twoOne t := list_eq_twoOne_of_alt t c.left ht hAlt
      have hc_eq : c = ⟨A, twoOne t, s1, rx :: rxs⟩ := by cases c; simp_all
      have hS := sweep_left_pos t (rx :: rxs) 0 (by omega)
      have hT : runP 1 (⟨A, [], s1, oneTwo t ++ (rx :: rxs)⟩, -(2 * (t : Int))) =
          some (⟨A, [], s0, twoOne t ++ (s2 :: rx :: rxs)⟩, -(2 * (t : Int)) - 1) := by
        simp [runP, stepP, coyote, move]
        rw [← List.cons_append, eia_s2_cons_oneTwo, List.append_assoc]; rfl
      have hW := walk_right_pos t [] (s2 :: rx :: rxs) (-(2 * (t : Int)) - 1) (by omega)
      have hE : runP 1 (⟨A, twoOne t ++ [], s0, s2 :: rx :: rxs⟩, -1) =
          some (⟨B, s1 :: twoOne t, s2, rx :: rxs⟩, 0) := by
        simp [runP, stepP, coyote, move]
      have hC : runP 1 (⟨B, s1 :: twoOne t, s2, rx :: rxs⟩, 0) =
          some (⟨C, s2 :: s1 :: twoOne t, rx, rxs⟩, 1) := by
        simp [runP, stepP, coyote, move]
      have h_to_turn : runP (2 * t + 1) (c, 0) =
          some (⟨A, [], s0, twoOne t ++ (s2 :: rx :: rxs)⟩, -(2 * (t : Int)) - 1) := by
        rw [hc_eq, eia_runP_add, hS.1]; simp only [Option.bind_some, Int.zero_sub, hT]
      have h_to_m1 : runP (2 * t + 1 + 4 * t) (c, 0) =
          some (⟨A, twoOne t ++ [], s0, s2 :: rx :: rxs⟩, -1) := by
        rw [eia_runP_add, h_to_turn]; simp only [Option.bind_some, hW.1]; congr 2; omega
      have h_to_e : runP (2 * t + 1 + 4 * t + 1) (c, 0) =
          some (⟨B, s1 :: twoOne t, s2, rx :: rxs⟩, 0) := by
        rw [eia_runP_add, h_to_m1]; simp only [Option.bind_some, hE]
      have h_to_c' : runP (2 * t + 1 + 4 * t + 1 + 1) (c, 0) =
          some (⟨C, s2 :: s1 :: twoOne t, rx, rxs⟩, 1) := by
        rw [eia_runP_add, h_to_e]; simp only [Option.bind_some, hC]
      refine ⟨k + (2 * t + 1 + 4 * t + 1), ⟨B, s1 :: twoOne t, s2, rx :: rxs⟩,
              ⟨C, s2 :: s1 :: twoOne t, rx, rxs⟩, by omega,
              at_add k _ c _ 0 0 hc h_to_e,
              by simpa [Nat.add_assoc] using at_add k _ c _ 0 1 hc h_to_c',
              ?_, rfl, Or.inl ⟨hs1, rfl⟩⟩
      intro j f q hkj hjm hfq
      have hd : runP (j - k) (c, 0) = some (f, q) := by
        apply runP_of_at_add k (j - k) c f 0 q hc; rwa [Nat.add_sub_of_le hkj]
      by_cases h1 : j - k ≤ 2 * t
      · rw [hc_eq] at hd; exact hS.2 (j - k) h1 f q hd
      · by_cases h2 : j - k ≤ 2 * t + 1 + 4 * t
        · have heq : j - k = (2 * t + 1) + (j - k - (2 * t + 1)) := by omega
          rw [heq, eia_runP_add, h_to_turn] at hd; simp only [Option.bind_some] at hd
          exact hW.2 (j - k - (2 * t + 1)) (by omega) f q hd
        · have heq : j - k = 2 * t + 1 + 4 * t + 1 := by omega
          rw [heq, h_to_e] at hd; injection hd with hpair; cases hpair; omega
    · have hodd : c.left.length % 2 = 1 := hPar.2.2.2.1 hA hs2
      obtain ⟨t, ht⟩ : ∃ t, c.left.length = 2 * t + 1 := ⟨c.left.length / 2, by omega⟩
      have hleft : c.left = s1 :: twoOne t := list_eq_s1_twoOne_of_alt t c.left ht hAlt
      have hc_eq : c = ⟨A, s1 :: twoOne t, s2, rx :: rxs⟩ := by cases c; simp_all
      have hStep0 : runP 1 (c, 0) =
          some (⟨A, twoOne t, s1, s1 :: rx :: rxs⟩, -1) := by
        rw [hc_eq]; simp [runP, stepP, coyote, move]
      have hS := sweep_left_pos t (s1 :: rx :: rxs) (-1) (by omega)
      have hT : runP 1 (⟨A, [], s1, oneTwo t ++ (s1 :: rx :: rxs)⟩, -1 - 2 * (t : Int)) =
          some (⟨A, [], s0, twoOne (t + 1) ++ (rx :: rxs)⟩, -1 - 2 * (t : Int) - 1) := by
        simp [runP, stepP, coyote, move]
        have hr : s2 :: (oneTwo t ++ (s1 :: rx :: rxs)) = twoOne (t + 1) ++ (rx :: rxs) := by
          rw [← List.cons_append, eia_s2_cons_oneTwo,
              show (s1 :: rx :: rxs) = [s1] ++ (rx :: rxs) from rfl,
              List.append_assoc, ← List.append_assoc [s2] [s1],
              show ([s2] ++ [s1] : List Sym) = [s2, s1] from rfl,
              ← List.append_assoc, eia_twoOne_snoc]
        rw [hr]
      have hW := walk_right_pos (t + 1) [] (rx :: rxs) (-1 - 2 * (t : Int) - 1) (by omega)
      have hB : runP 1 (⟨A, twoOne (t + 1) ++ [], s0, rx :: rxs⟩, 0) =
          some (⟨B, s1 :: twoOne (t + 1), rx, rxs⟩, 1) := by
        simp [runP, stepP, coyote, move]
      have h_to_sweep : runP (1 + 2 * t) (c, 0) =
          some (⟨A, [], s1, oneTwo t ++ (s1 :: rx :: rxs)⟩, -1 - 2 * (t : Int)) := by
        rw [eia_runP_add, hStep0]; simp only [Option.bind_some, hS.1]
      have h_to_turn : runP (1 + 2 * t + 1) (c, 0) =
          some (⟨A, [], s0, twoOne (t + 1) ++ (rx :: rxs)⟩, -1 - 2 * (t : Int) - 1) := by
        rw [eia_runP_add, h_to_sweep]; simp only [Option.bind_some, hT]
      have h_to_e : runP (1 + 2 * t + 1 + 4 * (t + 1)) (c, 0) =
          some (⟨A, twoOne (t + 1) ++ [], s0, rx :: rxs⟩, 0) := by
        rw [eia_runP_add, h_to_turn]; simp only [Option.bind_some, hW.1]; congr 2; omega
      have h_to_c' : runP (1 + 2 * t + 1 + 4 * (t + 1) + 1) (c, 0) =
          some (⟨B, s1 :: twoOne (t + 1), rx, rxs⟩, 1) := by
        rw [eia_runP_add, h_to_e]; simp only [Option.bind_some, hB]
      refine ⟨k + (1 + 2 * t + 1 + 4 * (t + 1)), ⟨A, twoOne (t + 1) ++ [], s0, rx :: rxs⟩,
              ⟨B, s1 :: twoOne (t + 1), rx, rxs⟩, by omega,
              at_add k _ c _ 0 0 hc h_to_e,
              by simpa [Nat.add_assoc] using at_add k _ c _ 0 1 hc h_to_c',
              ?_, rfl, Or.inr ⟨hs2, rfl⟩⟩
      intro j f q hkj hjm hfq
      have hd : runP (j - k) (c, 0) = some (f, q) := by
        apply runP_of_at_add k (j - k) c f 0 q hc; rwa [Nat.add_sub_of_le hkj]
      by_cases h0 : j - k = 0
      · rw [h0] at hd; simp [runP] at hd; rcases hd with ⟨_, rfl⟩; omega
      · by_cases h1 : j - k ≤ 1 + 2 * t
        · have heq : j - k = 1 + (j - k - 1) := by omega
          rw [heq, eia_runP_add, hStep0] at hd; simp only [Option.bind_some] at hd
          exact hS.2 (j - k - 1) (by omega) f q hd
        · have heq : j - k = (1 + 2 * t + 1) + (j - k - (1 + 2 * t + 1)) := by omega
          rw [heq, eia_runP_add, h_to_turn] at hd; simp only [Option.bind_some] at hd
          exact hW.2 (j - k - (1 + 2 * t + 1)) (by omega) f q hd

/-! ### Helper lemmas -/

private theorem exit_not_A_implies_C_s1 (d c : Config)
    (hstep : stepP (d, 1) = some (c, 0)) (hne : c.state ≠ A) :
    d.state = C ∧ d.head = s1 := by
  cases d with
  | mk st l x r =>
    cases st <;> cases x <;> cases l <;> cases r <;> simp [stepP, coyote, move] at hstep
    all_goals
      try (rcases hstep with ⟨rfl, _⟩; simp at hne)
      try (rcases hstep with ⟨_, hpos⟩; omega)
      try exact ⟨rfl, rfl⟩

private theorem exit_head_nonzero (n : Nat) (d c : Config)
    (hd : At n d 1) (hc : At (n + 1) c 0) :
    c.head = s1 ∨ c.head = s2 := by
  have hlo := lo_run_le_zero n d 1 hd
  have hlen : 1 ≤ d.left.length := by omega
  have hInv := LeftRegionInvariant n d 1 hd
  have h0 := hInv.1 0 (by omega) (by omega)
  have hstep : stepP (d, 1) = some (c, 0) := by
    simpa [runP] using runP_of_at_add n 1 d c 1 0 hd hc
  cases hl : d.left with
  | nil => simp [hl] at hlen
  | cons a rest =>
    rw [hl] at h0; simp only [List.getD_cons_zero] at h0
    have hchead : c.head = a := by
      cases d with
      | mk st l x r =>
        simp only at hl; subst hl
        cases st <;> cases x <;> cases r <;> simp [stepP, coyote, move] at hstep
        all_goals
          try (rcases hstep with ⟨rfl, _⟩; rfl)
          try (rcases hstep with ⟨_, hpos⟩; omega)
    rw [hchead, h0]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem right_nonempty_at_zero (n : Nat) (c : Config)
    (hc : At n c 0) (hn : 1 ≤ n) : c.right ≠ [] := by
  have h1 : At 1 ⟨B, [s1], s0, []⟩ 1 := rfl
  have hmono : ∀ m f q, At m f q → 1 ≤ m → 1 ≤ f.hiCell q := by
    intro m
    induction m with
    | zero => intro _ _ _ h; omega
    | succ m ih =>
      intro f q hfq hm
      by_cases hm0 : m = 0
      · subst hm0
        rcases at_unique 1 f q ⟨B, [s1], s0, []⟩ 1 hfq h1 with ⟨rfl, rfl⟩
        simp [Config.hiCell]
      · rcases at_predecessor m f q hfq with ⟨f', q', hf', hstep⟩
        have hprev := ih f' q' hf' (by omega)
        have hstep_hi : f'.hiCell q' ≤ f.hiCell q := by
          cases f' with
          | mk st l x r =>
            cases st <;> cases x <;> cases l <;> cases r <;>
              simp [stepP, coyote, move] at hstep
            all_goals
              rcases hstep with ⟨rfl, rfl⟩
              simp [Config.hiCell]
              try omega
        omega
  have hhi := hmono n c 0 hc hn
  simp [Config.hiCell] at hhi
  intro hnil; simp [hnil] at hhi

/-- A visit staying on cells `≥ 1` preserves cell 0 (`b.left.drop idx = a :: L` where `p = idx + 1`). -/
private theorem cell_zero_preserved_nat :
    ∀ (m : Nat) (b v : Config) (idx : Nat) (a : Sym) (L : List Sym),
      b.left.drop idx = a :: L →
      runP m (b, (idx : Int) + 1) = some (v, 0) →
      (∀ j < m, ∀ f q, runP j (b, (idx : Int) + 1) = some (f, q) → 1 ≤ q) →
      v.head = a := by
  intro m
  induction m with
  | zero =>
    intro b v idx a L _ hrun _
    simp [runP] at hrun; rcases hrun with ⟨_, h0⟩; omega
  | succ m ih =>
    intro b v idx a L hdrop hrun hsafe
    simp only [runP] at hrun
    cases hst : stepP (b, (idx : Int) + 1) with
    | none => simp [hst] at hrun
    | some nxt =>
      rcases nxt with ⟨b1, p1⟩
      rw [hst] at hrun; simp only [Option.bind_some] at hrun
      by_cases hm0 : m = 0
      · subst hm0
        simp [runP] at hrun; rcases hrun with ⟨rfl, rfl⟩
        have hidx0 : idx = 0 := by
          have := stepP_pos b b1 ((idx : Int) + 1) 0 hst; omega
        subst hidx0
        simp at hdrop
        cases b with
        | mk st l x r =>
          simp only at hdrop; subst hdrop
          cases st <;> cases x <;> cases r <;> simp [stepP, coyote, move] at hst
          all_goals
            try (rcases hst with ⟨rfl, _⟩; rfl)
            try (rcases hst with ⟨_, hpos⟩; omega)
      · have hp1_ge : 1 ≤ p1 := hsafe 1 (by omega) b1 p1 (by simp [runP, hst])
        have hstep_res : ∃ idx1 : Nat, p1 = (idx1 : Int) + 1 ∧ b1.left.drop idx1 = a :: L := by
          cases b with
          | mk st l x r =>
            cases st <;> cases x <;> cases l <;> cases r <;> simp [stepP, coyote, move] at hst
            all_goals
              rcases hst with ⟨rfl, rfl⟩
              first
              | (refine ⟨idx + 1, by omega, ?_⟩; exact hdrop)
              | (cases idx with
                 | zero => omega
                 | succ idx' =>
                   refine ⟨idx', by omega, ?_⟩
                   simp at hdrop
                   try exact hdrop)
        rcases hstep_res with ⟨idx1, hp1_eq, hdrop1⟩
        subst hp1_eq
        apply ih b1 v idx1 a L hdrop1 hrun
        intro j hj f q hfq
        exact hsafe (j + 1) (by omega) f q (by simp [runP, hst, hfq])

private theorem exists_last_one_to_zero (t : Nat) (e : Config)
    (he : At t e 0) (ht : 2 ≤ t) :
    ∃ k u v, k < t ∧ At k u 1 ∧ At (k + 1) v 0 ∧
      (∀ j f q, k + 1 ≤ j → j ≤ t → At j f q → q ≤ 0) := by
  have h1 : At 1 ⟨B, [s1], s0, []⟩ 1 := rfl
  have hex : ∃ k < t, ∃ u, At k u 1 := ⟨1, by omega, ⟨B, [s1], s0, []⟩, h1⟩
  have hmax : ∀ N, (∃ k < N, ∃ u, At k u 1) →
      ∃ k < N, (∃ u, At k u 1) ∧ ∀ j, k < j → j < N → ∀ f, ¬ At j f 1 := by
    intro N
    induction N with
    | zero => intro ⟨k, hk, _⟩; omega
    | succ N ih =>
      intro ⟨k, hk, hu⟩
      by_cases hN : ∃ u, At N u 1
      · exact ⟨N, by omega, hN, fun j hj1 hj2 _ _ => by omega⟩
      · have hlt : k < N := by
          apply Classical.byContradiction; intro hge
          have : k = N := by omega
          subst this; exact hN hu
        rcases ih ⟨k, hlt, hu⟩ with ⟨k0, hk0, hu0, hnone⟩
        refine ⟨k0, by omega, hu0, ?_⟩
        intro j hj1 hj2 f hf
        by_cases hjN : j = N
        · subst hjN; exact hN ⟨f, hf⟩
        · exact hnone j hj1 (by omega) f hf
  rcases hmax t hex with ⟨k, hkt, ⟨u, hu⟩, hnone⟩
  have hstep_pos : ∃ v qv, At (k + 1) v qv := by
    have hsplit : t = (k + 1) + (t - (k + 1)) := by omega
    rw [hsplit] at he
    cases hrun : runP (k + 1) (init, 0) with
    | none => unfold At at he; rw [eia_runP_add, hrun] at he; simp at he
    | some pair => exact ⟨pair.1, pair.2, hrun⟩
  rcases hstep_pos with ⟨v, qv, hv⟩
  have hle0 : ∀ j, k + 1 ≤ j → j ≤ t → ∀ f q, At j f q → q ≤ 0 := by
    intro j hkj hjt
    have hd : ∀ d, j + d = t → ∀ f q, At j f q → q ≤ 0 := by
      intro d
      induction d generalizing j with
      | zero =>
        intro hEq f q hfq
        have : j = t := by omega
        subst this
        have hu' := at_unique j f q e 0 hfq he
        omega
      | succ d ihd =>
        intro hEq f q hfq
        have hnxt : ∃ f' q', At (j + 1) f' q' := by
          have hsp : t = (j + 1) + d := by omega
          rw [hsp] at he
          cases hrun : runP (j + 1) (init, 0) with
          | none => unfold At at he; rw [eia_runP_add, hrun] at he; simp at he
          | some pair => exact ⟨pair.1, pair.2, hrun⟩
        rcases hnxt with ⟨f', q', hf'⟩
        have hq' : q' ≤ 0 := ihd (j + 1) (by omega) (by omega) (by omega) f' q' hf'
        have hst : stepP (f, q) = some (f', q') := by
          simpa [runP] using runP_of_at_add j 1 f f' q q' hfq hf'
        have hdiff := stepP_pos f f' q q' hst
        apply Classical.byContradiction; intro hgt
        have hq1 : q = 1 := by omega
        subst hq1
        exact hnone j (by omega) (by omega) f hfq
    exact hd (t - j) (by omega)
  have hqv_le : qv ≤ 0 := hle0 (k + 1) (by omega) (by omega) v qv hv
  have hst : stepP (u, 1) = some (v, qv) := by
    simpa [runP] using runP_of_at_add k 1 u v 1 qv hu hv
  have hdiff := stepP_pos u v 1 qv hst
  have hqv0 : qv = 0 := by omega
  subst hqv0
  exact ⟨k, u, v, hkt, hu, hv, fun j f q h1 h2 h3 => hle0 j h1 h2 f q h3⟩

private theorem bvisit_of_machine (n m : Nat) (b v : Config)
    (hbB : b.state = B)
    (hb : At n b 1) (hv : At (n + m) v 0)
    (hstay : ∀ j < m, ∀ f q, At (n + j) f q → 1 ≤ q) :
    BVisit (b.head :: b.right) v.right := by
  have hm_pos : 0 < m := by
    apply Classical.byContradiction; intro h0
    have hm0 : m = 0 := by omega
    subst hm0
    have hu := at_unique n b 1 v 0 hb hv; omega
  have hm_eq : m = (m - 1) + 1 := by omega
  have hrun : runP m (b, 1) = some (v, 0) := runP_of_at_add n m b v 1 0 hb hv
  rw [hm_eq, eia_runP_add] at hrun
  cases hmid : runP (m - 1) (b, 1) with
  | none => rw [hmid] at hrun; simp at hrun
  | some pair =>
    rcases pair with ⟨cm, pm⟩
    rw [hmid] at hrun; simp only [Option.bind_some] at hrun
    have hstep : stepP (cm, pm) = some (v, 0) := by simpa [runP] using hrun
    have hpm : pm = 1 := by
      have h1 : 1 ≤ pm := hstay (m - 1) (by omega) cm pm (at_add n (m - 1) b cm 1 pm hb hmid)
      have hd := stepP_pos cm v pm 0 hstep; omega
    subst hpm
    have hb' : ({ state := B, left := b.left, head := b.head, right := b.right } : Config) = b := by
      cases b; simp only at hbB; subst hbB; rfl
    have hsafe : ∀ j ≤ m - 1, ∀ d e,
        runP j (⟨B, b.left, b.head, b.right⟩, 1) = some (d, e) → 1 ≤ e := by
      intro j hj d e hd
      rw [hb'] at hd
      exact hstay j (by omega) d e (at_add n j b d 1 e hb hd)
    have hmid' : runP (m - 1) (⟨B, b.left, b.head, b.right⟩, 1) = some (cm, 1) := by rwa [hb']
    rcases runP_frame_back (m - 1) B b.head b.right b.left cm 1 hmid' hsafe with
      ⟨c0, hrun0, hrel, hsafe0⟩
    have hlen0 : c0.left.length = 0 := by
      have := left_len_run_at (m - 1) B b.head b.right 1 c0 1 hrun0 hsafe0
      simpa using this
    have hc0_nil : c0.left = [] := List.eq_nil_of_length_eq_zero hlen0
    have hstep0 : ∃ v0, stepP (c0, 1) = some (v0, 0) ∧ v0.right = v.right := by
      rw [hrel, hc0_nil] at hstep
      cases c0 with
      | mk st l x r =>
        simp only at hc0_nil; subst hc0_nil
        cases st <;> cases x <;> simp [stepP, coyote, move] at hstep
        all_goals
          first
          | (rcases hstep with ⟨_, hpos⟩; omega)
          | (cases hbl : b.left <;> rw [hbl] at hstep <;>
             (rcases hstep with ⟨rfl, _⟩; simp [stepP, coyote, move]))
    rcases hstep0 with ⟨v0, hst0, hvr⟩
    refine ⟨m, v0, ?_, ?_, hvr⟩
    · rw [hm_eq, eia_runP_add]; simp [hrun0, runP, hst0]
    · intro j hj d e hd
      exact hsafe0 j (by omega) d e (by simpa using hd)

/-- A dangerous zero-free word never returns to cell 0 in a `BVisit` (via `ScanReach`). -/
private theorem visit_danger_halts_local (w v : List Sym)
    (hzf : ∀ z ∈ w, z ≠ s0) (hdang : Dangerous w) (hbv : BVisit w v) : False := by
  rcases hbv with ⟨m, c, hrunm, hstaym, _⟩
  have hne : w ≠ [] := by
    intro hnil; subst hnil; simp [Dangerous, dangerRun] at hdang
  have hdl : dangerRun w.dropLast ≤ 2 := by
    have hstep3 : ∀ u y, dangerRun u = 3 → dangerRun (u ++ [y]) = 3 := by
      intro u y hu
      simp only [dangerRun] at hu ⊢
      rw [List.foldl_append, hu]
      cases y <;> rfl
    have hle3 : ∀ u, dangerRun u ≤ 3 := by
      intro u
      have : ∀ (q : Nat) (l : List Sym), q ≤ 3 → l.foldl dangerStep q ≤ 3 := by
        intro q l
        induction l generalizing q with
        | nil => intro hq; exact hq
        | cons x xs ih =>
          intro hq
          apply ih
          cases x <;> simp [dangerStep] <;> split <;> try omega
          all_goals (split <;> omega)
      exact this 0 u (by omega)
    have hsnoc_ex : ∀ (l : List Sym), l ≠ [] → ∃ u y, l = u ++ [y] ∧ l.dropLast = u := by
      intro l
      induction l with
      | nil => intro h; contradiction
      | cons a tl ih =>
        intro _
        cases tl with
        | nil => exact ⟨[], a, rfl, rfl⟩
        | cons b tl' =>
          rcases ih (by simp) with ⟨u, y, htl, hdl'⟩
          exact ⟨a :: u, y, by simp [htl], by simp [List.dropLast, hdl']⟩
    have hne3 : dangerRun w.dropLast ≠ 3 := by
      intro h3
      rcases hsnoc_ex w hne with ⟨u, y, hwu, hdu⟩
      rw [hdu] at h3
      have hw3 := hstep3 u y h3
      rw [← hwu] at hw3
      have hd2 : dangerRun w = 2 := hdang
      omega
    have := hle3 w.dropLast
    omega
  rcases ScanReach w [] hzf hdl with ⟨k, hrunk, hstayk⟩
  have hcfg0 : scanCfg [] w = ⟨B, [], w.headD s0, w.tail⟩ := by
    cases w with
    | nil => contradiction
    | cons x xs => rfl
  have hrunk' : runP k (⟨B, [], w.headD s0, w.tail⟩, 1) =
      some (scanCfg w [], (w.length : Int) + 1) := by
    simpa [hcfg0] using hrunk
  have hstayk' : StaysRight k ⟨B, [], w.headD s0, w.tail⟩ 1 := by
    simpa [hcfg0] using hstayk
  by_cases hle : m ≤ k
  · have hge := hstayk' m hle c 0 hrunm; omega
  · have hlt : k < m := by omega
    have hsplit : m = k + 1 + (m - k - 1) := by omega
    have hhalt : stepP (scanCfg w [], (w.length : Int) + 1) = none := by
      unfold scanCfg
      have hd2 : dangerRun w = 2 := hdang
      simp [hd2, scanState, stepP, coyote]
    rw [hsplit, eia_runP_add, eia_runP_add, hrunk'] at hrunm
    simp [runP, hhalt] at hrunm

/-! ### Concrete early trajectory checks (steps 0..17) -/

private theorem at_0 : At 0 ⟨A, [], s0, []⟩ 0 := rfl
private theorem at_1 : At 1 ⟨B, [s1], s0, []⟩ 1 := rfl
private theorem at_2 : At 2 ⟨A, [], s1, [s2]⟩ 0 := rfl
private theorem at_3 : At 3 ⟨A, [], s0, [s2, s2]⟩ (-1) := rfl
private theorem at_4 : At 4 ⟨B, [s1], s2, [s2]⟩ 0 := rfl
private theorem at_5 : At 5 ⟨C, [s2, s1], s2, []⟩ 1 := rfl
private theorem at_6 : At 6 ⟨A, [s2, s2, s1], s0, []⟩ 2 := rfl
private theorem at_7 : At 7 ⟨B, [s1, s2, s2, s1], s0, []⟩ 3 := rfl
private theorem at_8 : At 8 ⟨A, [s2, s2, s1], s1, [s2]⟩ 2 := rfl
private theorem at_9 : At 9 ⟨A, [s2, s1], s2, [s2, s2]⟩ 1 := rfl
private theorem at_10 : At 10 ⟨A, [s1], s2, [s1, s2, s2]⟩ 0 := rfl
private theorem at_11 : At 11 ⟨A, [], s1, [s1, s1, s2, s2]⟩ (-1) := rfl
private theorem at_12 : At 12 ⟨A, [], s0, [s2, s1, s1, s2, s2]⟩ (-2) := rfl
private theorem at_13 : At 13 ⟨B, [s1], s2, [s1, s1, s2, s2]⟩ (-1) := rfl
private theorem at_14 : At 14 ⟨C, [s2, s1], s1, [s1, s2, s2]⟩ 0 := rfl
private theorem at_15 : At 15 ⟨C, [s1], s2, [s0, s1, s2, s2]⟩ (-1) := rfl
private theorem at_16 : At 16 ⟨A, [s2, s1], s0, [s1, s2, s2]⟩ 0 := rfl
private theorem at_17 : At 17 ⟨B, [s1, s2, s1], s1, [s2, s2]⟩ 1 := rfl

private theorem exit_in_A_early (n : Nat) (c d : Config)
    (hd : At n d 1) (hc : At (n + 1) c 0) (hn : n < 6) : c.state = A := by
  match n with
  | 0 => exact absurd (at_unique 0 d 1 _ 0 hd at_0).2 (by omega)
  | 1 => rcases at_unique 2 c 0 _ 0 hc at_2 with ⟨rfl, _⟩; rfl
  | 2 => exact absurd (at_unique 2 d 1 _ 0 hd at_2).2 (by omega)
  | 3 => exact absurd (at_unique 3 d 1 _ (-1) hd at_3).2 (by omega)
  | 4 => exact absurd (at_unique 4 d 1 _ 0 hd at_4).2 (by omega)
  | 5 => exact absurd (at_unique 6 c 0 _ 2 hc at_6).2 (by omega)

private theorem entry_shape_early (n : Nat) (c d : Config)
    (hd : At n d 0) (hc : At (n + 1) c 1) (h6 : 6 ≤ n + 1) (h17 : n < 17) :
    (c.state = B ∧ c.head = s1) ∨
    (c.state = C ∧ c.head = s2 ∧ c.right ≠ [] ∧ c.rightSym ≠ s0) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => omega
  | 5 => exact absurd (at_unique 5 d 0 _ 1 hd at_5).2 (by omega)
  | 6 => exact absurd (at_unique 6 d 0 _ 2 hd at_6).2 (by omega)
  | 7 => exact absurd (at_unique 7 d 0 _ 3 hd at_7).2 (by omega)
  | 8 => exact absurd (at_unique 8 d 0 _ 2 hd at_8).2 (by omega)
  | 9 => exact absurd (at_unique 9 d 0 _ 1 hd at_9).2 (by omega)
  | 10 => exact absurd (at_unique 11 c 1 _ (-1) hc at_11).2 (by omega)
  | 11 => exact absurd (at_unique 11 d 0 _ (-1) hd at_11).2 (by omega)
  | 12 => exact absurd (at_unique 12 d 0 _ (-2) hd at_12).2 (by omega)
  | 13 => exact absurd (at_unique 13 d 0 _ (-1) hd at_13).2 (by omega)
  | 14 => exact absurd (at_unique 15 c 1 _ (-1) hc at_15).2 (by omega)
  | 15 => exact absurd (at_unique 15 d 0 _ (-1) hd at_15).2 (by omega)
  | 16 =>
    rcases at_unique 17 c 1 _ 1 hc at_17 with ⟨rfl, _⟩
    exact Or.inl ⟨rfl, rfl⟩
  | _ + 17 => omega

/-! ### Joint strong induction proving `ExitInA` and strengthened `EntryShape` -/

private theorem exit_and_entry_joint :
    ∀ n,
      (∀ c d, At n d 1 → At (n + 1) c 0 → c.state = A) ∧
      (∀ c d, At n d 0 → At (n + 1) c 1 → 6 ≤ n + 1 →
        (c.state = B ∧ c.head = s1) ∨
        (c.state = C ∧ c.head = s2 ∧ c.right ≠ [] ∧ c.rightSym ≠ s0)) := by
  intro n
  refine Nat.strongRecOn (motive := fun n =>
      (∀ c d, At n d 1 → At (n + 1) c 0 → c.state = A) ∧
      (∀ c d, At n d 0 → At (n + 1) c 1 → 6 ≤ n + 1 →
        (c.state = B ∧ c.head = s1) ∨
        (c.state = C ∧ c.head = s2 ∧ c.right ≠ [] ∧ c.rightSym ≠ s0))) n ?_
  intro n ih
  constructor
  · -- Part 1: ExitInA at step n
    intro c d hd hc
    by_cases hlt : n < 6
    · exact exit_in_A_early n c d hd hc hlt
    · apply Classical.byContradiction; intro hneA
      have hstep : stepP (d, 1) = some (c, 0) := by
        simpa [runP] using runP_of_at_add n 1 d c 1 0 hd hc
      rcases exit_not_A_implies_C_s1 d c hstep hneA with ⟨hdC, hds1⟩
      have hneq : n = (n - 1) + 1 := by omega
      rw [hneq] at hd
      rcases at_predecessor (n - 1) d 1 hd with ⟨prev, pprev, hprev, hst_prev⟩
      have hpprev0 : pprev = 0 := by
        have hdiff := stepP_pos prev d pprev 1 hst_prev
        by_cases h2 : pprev = 2
        · subst h2
          have hprevCs1 : prev.state = C ∧ prev.head = s1 := by
            cases prev with
            | mk st l x r =>
              cases st <;> cases x <;> cases l <;> cases r <;> simp [stepP, coyote, move] at hst_prev
              all_goals
                try (rcases hst_prev with ⟨rfl, _⟩; simp at hdC)
                try (rcases hst_prev with ⟨_, hpos⟩; omega)
                try exact ⟨rfl, rfl⟩
          have hls := CRunsShort prev (reachable_of_at (n - 1) prev 2 hprev) hprevCs1.1 hprevCs1.2
          have hdhead : d.head = prev.leftSym := by
            cases prev with
            | mk st l x r =>
              simp only at hprevCs1; rcases hprevCs1 with ⟨rfl, rfl⟩
              cases l <;> simp [stepP, coyote, move, Config.leftSym] at hst_prev ⊢
              all_goals (rcases hst_prev with ⟨rfl, _⟩; rfl)
          rw [hdhead, hls] at hds1; cases hds1
        · omega
      subst hpprev0
      have hES := (ih (n - 1) (by omega)).2 d prev hprev hd (by omega)
      rcases hES with ⟨hB, _⟩ | ⟨_, hs2, _, _⟩
      · rw [hdC] at hB; cases hB
      · rw [hds1] at hs2; cases hs2
  · -- Part 2: EntryShape + (B => head = s1) at step n + 1
    intro c d hd hc h6
    by_cases hlt17 : n < 17
    · exact entry_shape_early n c d hd hc h6 hlt17
    · -- n ≥ 17: find last 1 -> 0 exit k < n
      rcases exists_last_one_to_zero n d hd (by omega) with
        ⟨k, u, v, hk_lt, hu, hv, hstay_le0⟩
      have hvA : v.state = A := (ih k (by omega)).1 v u hu hv
      have hv_head := exit_head_nonzero k u v hu hv
      have hv_R := right_nonempty_at_zero (k + 1) v hv (by omega)
      rcases trip_from_A (k + 1) v hv hvA hv_head hv_R with
        ⟨m, e, c', hkm, hm, hm1, htrip_le0, hword, hcase⟩
      have hm_eq : m = n := by
        apply Classical.byContradiction; intro hne
        by_cases hltm : m < n
        · have h1 := hstay_le0 (m + 1) c' 1 (by omega) (by omega) hm1; omega
        · have h1 := htrip_le0 (n + 1) c 1 (by omega) (by omega) hc; omega
      rw [hm_eq] at hm hm1 htrip_le0 hkm
      have hc_eq : c' = c := (at_unique (n + 1) c' 1 c 1 hm1 hc).1
      rw [hc_eq] at hword hcase hm1
      -- Find last 0 -> 1 entry j < k before (u, 1)
      rcases exists_last_zero_to_one k u 1 hu (by omega) with
        ⟨j, a, b, hjk, ha, hb, hmax_j⟩
      -- Note j + 1 ≥ 6: if j < 5, then j = 0 (exits at 2 -> trip hits 5 -> n = 4 < 17)
      -- or j = 4 (exits at 10 -> trip hits 17 -> n = 16 < 17)
      have hj6 : 6 ≤ j + 1 := by
        apply Classical.byContradiction; intro hlt6
        -- Every 0 -> 1 entry with j < 5 is j = 0 or j = 4
        have hj04 : j = 0 ∨ j = 4 := by
          match j with
          | 0 => exact Or.inl rfl
          | 1 => exact absurd (at_unique 1 a 0 _ 1 ha at_1).2 (by omega)
          | 2 => exact absurd (at_unique 3 b 1 _ (-1) hb at_3).2 (by omega)
          | 3 => exact absurd (at_unique 3 a 0 _ (-1) ha at_3).2 (by omega)
          | 4 => exact Or.inr rfl
          | _ + 5 => omega
        rcases hj04 with rfl | rfl
        · -- j = 0: at step 2 we are at 0, so k = 1, v = at_2, trip reaches 1 at step 5, so n = 4
          have hk1 : k = 1 := by
            apply Classical.byContradiction; intro hne1
            have hlt2 : 2 ≤ k := by omega
            -- At step 2 we are at 0, between 2 and k we must cross 0 -> 1 at some j' ≥ 2 > 0
            rcases exists_zero_to_one_between (k - 2) 2 _ u 1
              at_2 (by simpa [Nat.add_sub_of_le hlt2] using hu) (by omega) with
              ⟨j', a', b', hj'ge, hj'lt, ha', hb'⟩
            have := hmax_j j' a' b' (by omega) ha' hb'; omega
          subst hk1
          -- From v at step 2, at_5 is at cell 1, so n ≤ 4!
          have h5 : 5 ≤ n := by omega
          have hbad := hstay_le0 5 _ 1 (by omega) h5 at_5; omega
        · -- j = 4: at step 10 we are at 0, so k ≤ 9, and at step 17 we are at 1, so n ≤ 16!
          have hk9 : k ≤ 9 := by
            apply Classical.byContradiction; intro hgt9
            have hlt10 : 10 ≤ k := by omega
            rcases exists_zero_to_one_between (k - 10) 10 _ u 1
              at_10 (by simpa [Nat.add_sub_of_le hlt10] using hu) (by omega) with
              ⟨j', a', b', hj'ge, hj'lt, ha', hb'⟩
            have := hmax_j j' a' b' (by omega) ha' hb'; omega
          have hbad := hstay_le0 17 _ 1 (by omega) (by omega) at_17; omega
      -- Now apply IH (Part 2) at j < k < n!
      have hb_shape := (ih j (by omega)).2 b a ha hb hj6
      -- Show the visit from j + 1 to k + 1 stays ≥ 1
      have hj_le : j + 1 ≤ k + 1 := by omega
      have hrun_visit : runP (k + 1 - (j + 1)) (b, 1) = some (v, 0) := by
        apply runP_of_at_add (j + 1) (k + 1 - (j + 1)) b v 1 0 hb
        rwa [Nat.add_sub_of_le hj_le]
      have hstay_visit : ∀ i < k + 1 - (j + 1), ∀ f q,
          runP i (b, 1) = some (f, q) → 1 ≤ q := by
        intro i hi f q hfq
        have hat := at_add (j + 1) i b f 1 q hb hfq
        by_cases hlt_k : j + 1 + i < k
        · exact post_last_pos k u 1 hu (by omega) j a b hjk ha hb hmax_j (j + 1 + i) f q (by omega) hlt_k hat
        · have heqk : j + 1 + i = k := by omega
          rw [heqk] at hat
          have := (at_unique k f q u 1 hat hu).2; omega
      -- Cell 0 at entry b is preserved to v.head
      have hstep_ab : stepP (a, 0) = some (b, 1) := by
        simpa [runP] using runP_of_at_add j 1 a b 0 1 ha hb
      have hb_left_vhead : ∃ w L, b.left = w :: L ∧ v.head = w := by
        cases hbl : b.left with
        | nil =>
          cases a with
          | mk st l x r =>
            cases st <;> cases x <;> cases l <;> cases r <;> simp [stepP, coyote, move] at hstep_ab
            all_goals
              try (rcases hstep_ab with ⟨rfl, _⟩; simp at hbl)
              try (rcases hstep_ab with ⟨_, hpos⟩; omega)
        | cons w L =>
          refine ⟨w, L, rfl, ?_⟩
          exact cell_zero_preserved_nat (k + 1 - (j + 1)) b v 0 w L (by simp [hbl])
            (by simpa using hrun_visit) (by simpa using hstay_visit)
      rcases hb_left_vhead with ⟨w, L, hbl, hvh⟩
      rcases hb_shape with ⟨hbB, hb_s1⟩ | ⟨hbC, hb_s2, hb_rne, hb_rsym⟩
      · -- Previous visit was a B-visit with b.head = s1!
        -- Entering in B wrote s1 on cell 0, so v.head = s1, hence c.state = C.
        have hw_s1 : w = s1 := by
          cases a with
          | mk st l x r =>
            cases st <;> cases x <;> cases l <;> cases r <;> simp [stepP, coyote, move] at hstep_ab
            all_goals
              first
              | (rcases hstep_ab with ⟨_, hpos⟩; omega)
              | (subst hstep_ab; simp only at hbB hbl; try cases hbB
                 try (injection hbl with hw' _; exact hw'.symm))
        have hv_s1 : v.head = s1 := by rw [hvh, hw_s1]
        have hcC : c.state = C := by
          rcases hcase with ⟨_, hC⟩ | ⟨hs2, _⟩
          · exact hC
          · rw [hv_s1] at hs2; cases hs2
        have hbv : BVisit (b.head :: b.right) v.right := by
          apply bvisit_of_machine (j + 1) (k + 1 - (j + 1)) b v hbB hb
          · rwa [Nat.add_sub_of_le hj_le]
          · intro i hi f q hat
            exact hstay_visit i hi f q (runP_of_at_add (j + 1) i b f 1 q hb hat)
        have hzf : ∀ y ∈ (b.head :: b.right), y ≠ s0 :=
          EntryWordsZeroFree j b a ha hb hbB (by omega)
        have hndang : ¬ Dangerous (b.head :: b.right) := fun hdang =>
          visit_danger_halts_local (b.head :: b.right) v.right hzf hdang hbv
        have hbv_vw : BVisit (b.head :: b.right) (visitWord (b.head :: b.right)) :=
          VisitWordCorrect (b.head :: b.right) hzf hndang
        have hvw : v.right = visitWord (b.head :: b.right) :=
          BVisitDeterministic (b.head :: b.right) v.right (visitWord (b.head :: b.right)) hbv hbv_vw
        rw [hb_s1] at hzf hndang hvw
        rcases VisitWordShape b.right hzf hndang with ⟨y, r, hshape, hyne⟩
        rw [hvw, hshape] at hword
        injection hword with hchead hcr
        refine Or.inr ⟨hcC, hchead, ?_, ?_⟩
        · rw [hcr]; simp
        · rw [Config.rightSym, hcr]; simpa using hyne
      · -- Previous visit was a C-visit with b.head = s2, b.right = y :: r, y ≠ s0!
        -- Entering in C wrote s2 on cell 0, so v.head = s2, hence c.state = B.
        have hw_s2 : w = s2 := by
          cases a with
          | mk st l x r =>
            cases st <;> cases x <;> cases l <;> cases r <;> simp [stepP, coyote, move] at hstep_ab
            all_goals
              first
              | (rcases hstep_ab with ⟨_, hpos⟩; omega)
              | (subst hstep_ab; simp only at hbC hbl; try cases hbC
                 try (injection hbl with hw' _; exact hw'.symm))
        have hv_s2 : v.head = s2 := by rw [hvh, hw_s2]
        have hcB : c.state = B := by
          rcases hcase with ⟨hs1, _⟩ | ⟨_, hB⟩
          · rw [hv_s2] at hs1; cases hs1
          · exact hB
        -- By runP_three_cVisit, this C-visit exits in 3 steps with v.right = s1 :: flipSym y :: r!
        cases hbr : b.right with
        | nil => contradiction
        | cons y r =>
          have hyne : y ≠ s0 := by
            rw [Config.rightSym, hbr] at hb_rsym; simpa using hb_rsym
          have hb_eq : b = ⟨C, w :: L, s2, y :: r⟩ := by
            cases b; simp_all
          have h3 := runP_three_cVisit w L r y hyne 1
          -- After 3 steps from (b, 1), head is at cell 0 with right = s1 :: flipSym y :: r
          have h3_at : At (j + 1 + 3) ⟨A, L, w, s1 :: (if y = s1 then s2 else s1) :: r⟩ 0 := by
            apply at_add (j + 1) 3 b _ 1 0 hb
            rw [hb_eq]; simpa using h3
          -- Since visit stays ≥ 1 for i < k + 1 - (j + 1), we must have k + 1 - (j + 1) ≤ 3
          have hle3 : k + 1 - (j + 1) ≤ 3 := by
            apply Classical.byContradiction; intro hgt3
            have hbad := hstay_visit 3 (by omega) _ 0 (by rw [hb_eq]; simpa using h3)
            omega
          -- And for i < 3, the C-visit stays ≥ 1, so k + 1 - (j + 1) = 3!
          have hge3 : 3 ≤ k + 1 - (j + 1) := by
            have h1step : runP 1 (b, 1) = some (⟨A, s2 :: w :: L, y, r⟩, 2) := by
              rw [hb_eq]; simp [runP, stepP, coyote, move]
            have h2step : runP 2 (b, 1) = some (⟨A, w :: L, s2, flipSym y :: r⟩, 1) := by
              rw [hb_eq]; cases y with
              | s0 => exact absurd rfl hyne
              | s1 => simp [runP, stepP, coyote, move, flipSym]
              | s2 => simp [runP, stepP, coyote, move, flipSym]
            apply Classical.byContradiction; intro hlt3
            have hdiff := k + 1 - (j + 1)
            by_cases h0 : k + 1 - (j + 1) = 0
            · rw [h0] at hrun_visit; simp [runP] at hrun_visit
            · by_cases h1 : k + 1 - (j + 1) = 1
              · rw [h1, h1step] at hrun_visit; simp at hrun_visit
              · have h2 : k + 1 - (j + 1) = 2 := by omega
                rw [h2, h2step] at hrun_visit; simp at hrun_visit
          have heq3 : k + 1 = j + 1 + 3 := by omega
          rw [heq3] at hv
          have hv_eq := (at_unique (j + 1 + 3) v 0 _ 0 hv h3_at).1
          subst hv_eq
          simp only at hword
          injection hword with hchead _
          exact Or.inl ⟨hcB, hchead⟩

private theorem trip_rule_local : Targets.TripRule := fun n c d hd hc h6 =>
  trip_from_A (n + 1) c hc ((exit_and_entry_joint n).1 c d hd hc)
    (exit_head_nonzero n d c hd hc)
    (right_nonempty_at_zero (n + 1) c hc (by omega))

private theorem machine_visit_is_bvisit_local : Targets.MachineVisitIsBVisit :=
  fun n c _ m e _ hc hcB he hstay => bvisit_of_machine (n + 1) m c e hcB hc he hstay

private theorem visit_danger_halts_target : Targets.VisitDangerHalts :=
  fun w v hzf hbv hdang => visit_danger_halts_local w v hzf hdang hbv

theorem MachineFollowsTick : Targets.MachineFollowsTick :=
  MachineFollowsTickFromParts
    trip_rule_local
    machine_visit_is_bvisit_local
    visit_danger_halts_target
    VisitWordCorrect
    VisitWordShape

end WilyCoyote.Solved
