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
import WilyCoyote.Proofs.RunFrame
import WilyCoyote.Proofs.RunFrameBack
import WilyCoyote.Proofs.ReachableAt
import WilyCoyote.Proofs.ExitInA
import WilyCoyote.Proofs.EntryShape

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

private theorem rp_add (m n : Nat) (x : Config × Int) :
    runP (m + n) x = (runP m x).bind (runP n) := by
  induction m generalizing x with
  | zero => simp [runP]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [runP]
    cases h : stepP x with
    | none => simp
    | some y => simpa [h] using ih y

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

private theorem swlp :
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
    · rw [hsplit, rp_add, h2]
      simp only [Option.bind_some, htail.1, hfinal_r]
      congr 2; omega
    · intro j hj f q hrun
      by_cases hj0 : j = 0
      · subst hj0; simp [runP] at hrun; rcases hrun with ⟨_, rfl⟩; exact hp
      · by_cases hj1 : j = 1
        · subst hj1; rw [hstep1] at hrun; injection hrun with heq; cases heq; omega
        · have hjeq : j = 2 + (j - 2) := by omega
          rw [hjeq, rp_add, h2] at hrun
          simp only [Option.bind_some] at hrun
          exact htail.2 (j - 2) (by omega) f q hrun

private theorem wrp :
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
    · rw [hsplit, rp_add, h4]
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
              rw [hjeq, rp_add, h4] at hrun
              simp only [Option.bind_some] at hrun
              exact htail.2 (j - 4) (by omega) f q hrun

private theorem le21 :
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

private theorem les121 (t : Nat) (l : List Sym)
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
    have hrest : rest = twoOne t := le21 t rest hlen' (by
      intro i hi
      have h := halt (i + 1) (by simp; omega)
      simp only [List.getD_cons_succ, List.length_cons] at h
      have heq : rest.length - (i + 1) = rest.length - 1 - i := by omega
      simpa [heq] using h)
    rw [hrest]

private theorem rnez (n : Nat) (c : Config)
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
private theorem czp :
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
  rw [hm_eq, rp_add] at hrun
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
    · rw [hm_eq, rp_add]; simp [hrun0, runP, hst0]
    · intro j hj d e hd
      exact hsafe0 j (by omega) d e (by simpa using hd)

/-- A dangerous zero-free word never returns to cell 0 in a `BVisit` (via `ScanReach`). -/
private theorem wlb_scanMids_length (a : Nat) (u : List Sym) :
    (scanMids a u).length = u.length := by
  induction u generalizing a with
  | nil => rfl
  | cons x xs ih => simp [scanMids, ih]

private theorem wlb_dropLast_snoc (u : List Sym) (y : Sym) :
    (u ++ [y]).dropLast = u := by
  induction u with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b tl' => simp [List.dropLast, ih]

private theorem wlb_getLast?_snoc (u : List Sym) (y : Sym) :
    (u ++ [y]).getLast? = some y := by
  induction u with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b tl' => simpa using ih

private theorem wlb_scanOut_snoc (u : List Sym) (y : Sym) :
    scanOut (u ++ [y]) = scanMids 0 u ++ [scanLast (dangerRun u) y] := by
  simp [scanOut, wlb_getLast?_snoc, wlb_dropLast_snoc]

private theorem sol (u : List Sym) :
    (scanOut u).length = u.length := by
  cases u with
  | nil => rfl
  | cons x xs =>
    have hne : (x :: xs) ≠ [] := by simp
    have hex : ∀ (l : List Sym), l ≠ [] → ∃ u' y, l = u' ++ [y] := by
      intro l; induction l with
      | nil => intro h; contradiction
      | cons a tl ih =>
        intro _
        cases tl with
        | nil => exact ⟨[], a, rfl⟩
        | cons b tl' => rcases ih (by simp) with ⟨u', y, h⟩; exact ⟨a :: u', y, by simp [h]⟩
    rcases hex (x :: xs) hne with ⟨u', y, h⟩
    rw [h, wlb_scanOut_snoc]; simp [wlb_scanMids_length]

private theorem wlb_twoOne_length (t : Nat) : (twoOne t).length = 2 * t := by
  induction t with
  | zero => rfl
  | succ k ih => simp [twoOne, ih]; omega

private theorem ts1 (k : Nat) (c : Config)
    (hc : At k c 0) (hA : c.state = A) (hs1 : c.head = s1) (hR : c.right ≠ []) :
    ∃ turn e1 c' L1,
      At (k + c.left.length + 1) turn (-(c.left.length : Int) - 1) ∧
      turn.width = c.width + 1 ∧
      At (k + 3 * c.left.length + 2) e1 0 ∧
      At (k + 3 * c.left.length + 3) c' 1 ∧
      c'.state = C ∧
      c'.left = s2 :: L1 ∧
      L1.length = c.left.length + 1 ∧
      c'.head :: c'.right = c.right ∧
      c'.width = c.width + 1 := by
  have hInv := LeftRegionInvariant k c 0 hc
  have hAlt : ∀ i, i < c.left.length →
      c.left.getD i s0 = if (c.left.length - 1 - i) % 2 = 0 then s1 else s2 := by
    intro i hi; exact hInv.1 i hi (by omega)
  have heven : c.left.length % 2 = 0 := (hInv.2.1 (by omega)).2.1 hA hs1
  obtain ⟨t, ht⟩ : ∃ t, c.left.length = 2 * t := ⟨c.left.length / 2, by omega⟩
  have hleft : c.left = twoOne t := le21 t c.left ht hAlt
  cases hR_eq : c.right with
  | nil => contradiction
  | cons rx rxs =>
    have hc_eq : c = ⟨A, twoOne t, s1, rx :: rxs⟩ := by cases c; simp_all
    have hS := swlp t (rx :: rxs) 0 (by omega)
    have hT : runP 1 (⟨A, [], s1, oneTwo t ++ (rx :: rxs)⟩, -(2 * (t : Int))) =
        some (⟨A, [], s0, twoOne t ++ (s2 :: rx :: rxs)⟩, -(2 * (t : Int)) - 1) := by
      simp [runP, stepP, coyote, move]
      rw [← List.cons_append, eia_s2_cons_oneTwo, List.append_assoc]; rfl
    have hW := wrp t [] (s2 :: rx :: rxs) (-(2 * (t : Int)) - 1) (by omega)
    have hE : runP 1 (⟨A, twoOne t ++ [], s0, s2 :: rx :: rxs⟩, -1) =
        some (⟨B, s1 :: twoOne t, s2, rx :: rxs⟩, 0) := by
      simp [runP, stepP, coyote, move]
    have hC : runP 1 (⟨B, s1 :: twoOne t, s2, rx :: rxs⟩, 0) =
        some (⟨C, s2 :: s1 :: twoOne t, rx, rxs⟩, 1) := by
      simp [runP, stepP, coyote, move]
    have h_to_turn : runP (2 * t + 1) (c, 0) =
        some (⟨A, [], s0, twoOne t ++ (s2 :: rx :: rxs)⟩, -(2 * (t : Int)) - 1) := by
      rw [hc_eq, rp_add, hS.1]; simp only [Option.bind_some, Int.zero_sub, hT]
    have h_to_e1 : runP (6 * t + 2) (c, 0) =
        some (⟨B, s1 :: twoOne t, s2, rx :: rxs⟩, 0) := by
      rw [show 6 * t + 2 = (2 * t + 1) + 4 * t + 1 by omega,
          rp_add, rp_add, h_to_turn]
      simp only [Option.bind_some]
      have hW1 : runP (4 * t) (⟨A, [], s0, twoOne t ++ (s2 :: rx :: rxs)⟩, -(2 * (t : Int)) - 1) =
          some (⟨A, twoOne t ++ [], s0, s2 :: rx :: rxs⟩, -1) := by
        rw [hW.1]; congr 2; omega
      rw [hW1]; simp only [Option.bind_some, hE]
    have h_to_c' : runP (6 * t + 3) (c, 0) =
        some (⟨C, s2 :: s1 :: twoOne t, rx, rxs⟩, 1) := by
      rw [show 6 * t + 3 = (6 * t + 2) + 1 by omega, rp_add, h_to_e1]
      simp only [Option.bind_some, hC]
    refine ⟨⟨A, [], s0, twoOne t ++ (s2 :: rx :: rxs)⟩,
            ⟨B, s1 :: twoOne t, s2, rx :: rxs⟩,
            ⟨C, s2 :: s1 :: twoOne t, rx, rxs⟩,
            s1 :: twoOne t,
      ?_, ?_, ?_, ?_, rfl, rfl, ?_, rfl, ?_⟩
    · have := at_add k (2 * t + 1) c _ 0 _ hc h_to_turn
      simpa [ht, Nat.add_assoc] using this
    · rw [hc_eq]; simp [Config.width, wlb_twoOne_length]; omega
    · have := at_add k (6 * t + 2) c _ 0 0 hc h_to_e1
      have heq : k + 3 * c.left.length + 2 = k + (6 * t + 2) := by omega
      rwa [heq]
    · have := at_add k (6 * t + 3) c _ 0 1 hc h_to_c'
      have heq : k + 3 * c.left.length + 3 = k + (6 * t + 3) := by omega
      rwa [heq]
    · simp [wlb_twoOne_length, ht]
    · rw [hc_eq]; simp [Config.width, wlb_twoOne_length]; omega

private theorem ts2 (k : Nat) (c : Config)
    (hc : At k c 0) (hA : c.state = A) (hs2 : c.head = s2) (hR : c.right ≠ []) :
    ∃ turn d' c',
      At (k + c.left.length + 1) turn (-(c.left.length : Int) - 1) ∧
      turn.width = c.width + 1 ∧
      At (k + 3 * c.left.length + 3) d' 0 ∧
      At (k + 3 * c.left.length + 4) c' 1 ∧
      c'.state = B ∧
      c'.left.length = c.left.length + 2 ∧
      c'.head :: c'.right = c.right ∧
      c'.width = c.width + 1 := by
  have hInv := LeftRegionInvariant k c 0 hc
  have hAlt : ∀ i, i < c.left.length →
      c.left.getD i s0 = if (c.left.length - 1 - i) % 2 = 0 then s1 else s2 := by
    intro i hi; exact hInv.1 i hi (by omega)
  have hodd : c.left.length % 2 = 1 := (hInv.2.1 (by omega)).2.2.2.1 hA hs2
  obtain ⟨t, ht⟩ : ∃ t, c.left.length = 2 * t + 1 := ⟨c.left.length / 2, by omega⟩
  have hleft : c.left = s1 :: twoOne t := les121 t c.left ht hAlt
  cases hR_eq : c.right with
  | nil => contradiction
  | cons rx rxs =>
    have hc_eq : c = ⟨A, s1 :: twoOne t, s2, rx :: rxs⟩ := by cases c; simp_all
    have hStep0 : runP 1 (c, 0) = some (⟨A, twoOne t, s1, s1 :: rx :: rxs⟩, -1) := by
      rw [hc_eq]; simp [runP, stepP, coyote, move]
    have hS := swlp t (s1 :: rx :: rxs) (-1) (by omega)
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
    have hW := wrp (t + 1) [] (rx :: rxs) (-1 - 2 * (t : Int) - 1) (by omega)
    have hB : runP 1 (⟨A, twoOne (t + 1) ++ [], s0, rx :: rxs⟩, 0) =
        some (⟨B, s1 :: twoOne (t + 1), rx, rxs⟩, 1) := by
      simp [runP, stepP, coyote, move]
    have h_to_turn : runP (2 * t + 2) (c, 0) =
        some (⟨A, [], s0, twoOne (t + 1) ++ (rx :: rxs)⟩, -1 - 2 * (t : Int) - 1) := by
      rw [show 2 * t + 2 = 1 + 2 * t + 1 by omega, rp_add, rp_add, hStep0]
      simp only [Option.bind_some, hS.1, hT]
    have h_to_d' : runP (6 * t + 6) (c, 0) =
        some (⟨A, twoOne (t + 1) ++ [], s0, rx :: rxs⟩, 0) := by
      rw [show 6 * t + 6 = (2 * t + 2) + 4 * (t + 1) by omega, rp_add, h_to_turn]
      simp only [Option.bind_some]
      rw [hW.1]; congr 2; omega
    have h_to_c' : runP (6 * t + 7) (c, 0) =
        some (⟨B, s1 :: twoOne (t + 1), rx, rxs⟩, 1) := by
      rw [show 6 * t + 7 = (6 * t + 6) + 1 by omega, rp_add, h_to_d']
      simp only [Option.bind_some, hB]
    refine ⟨⟨A, [], s0, twoOne (t + 1) ++ (rx :: rxs)⟩,
            ⟨A, twoOne (t + 1) ++ [], s0, rx :: rxs⟩,
            ⟨B, s1 :: twoOne (t + 1), rx, rxs⟩,
            ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_⟩
    · have := at_add k (2 * t + 2) c _ 0 _ hc h_to_turn
      have heq1 : k + c.left.length + 1 = k + (2 * t + 2) := by omega
      have heq2 : -(c.left.length : Int) - 1 = -1 - 2 * (t : Int) - 1 := by omega
      rw [heq1, heq2]; exact this
    · rw [hc_eq]; simp [Config.width, wlb_twoOne_length]; omega
    · have := at_add k (6 * t + 6) c _ 0 0 hc h_to_d'
      have heq : k + 3 * c.left.length + 3 = k + (6 * t + 6) := by omega
      rwa [heq]
    · have := at_add k (6 * t + 7) c _ 0 1 hc h_to_c'
      have heq : k + 3 * c.left.length + 4 = k + (6 * t + 7) := by omega
      rwa [heq]
    · simp [wlb_twoOne_length, ht]; omega
    · rw [hc_eq]; simp [Config.width, wlb_twoOne_length]; omega

private theorem wlb_width_step_ge (c c' : Config) (p q : Int)
    (h : stepP (c, p) = some (c', q)) : c.width ≤ c'.width := by
  rcases c with ⟨s, l, x, r⟩
  cases s <;> cases x <;> cases l <;> cases r <;>
    simp [stepP, coyote, move, Config.width] at h ⊢
  all_goals (rcases h with ⟨rfl, rfl⟩; simp <;> omega)

private theorem wm (n m : Nat) (c d : Config) (p q : Int)
    (hle : n ≤ m) (hn : At n c p) (hm : At m d q) : c.width ≤ d.width := by
  have hrun : runP (m - n) (c, p) = some (d, q) := by
    apply runP_of_at_add n (m - n) c d p q hn; rwa [Nat.add_sub_of_le hle]
  suffices ∀ k (c d : Config) (p q : Int), runP k (c, p) = some (d, q) → c.width ≤ d.width from
    this (m - n) c d p q hrun
  intro k
  induction k with
  | zero => intro c d p q h; simp [runP] at h; rcases h with ⟨rfl, _⟩; omega
  | succ k' ih =>
    intro c d p q h
    simp only [runP] at h
    cases hst : stepP (c, p) with
    | none => rw [hst] at h; simp at h
    | some cp' =>
      rw [hst] at h; simp only [Option.bind_some] at h
      exact Nat.le_trans (wlb_width_step_ge c cp'.1 p cp'.2 hst) (ih cp'.1 d cp'.2 q h)

private theorem wlb_at_of_run (n : Nat) (c : Config) (h : run coyote n init = some c) :
    ∃ p, At n c p := by
  suffices ∀ k (a b : Config) (p : Int), run coyote k a = some b →
      ∃ q, runP k (a, p) = some (b, q) from this n init c 0 h
  intro k
  induction k with
  | zero => intro a b p h; simp [run] at h; subst h; exact ⟨p, rfl⟩
  | succ k' ih =>
    intro a b p h
    simp only [run] at h
    cases hs : step coyote a with
    | none => rw [hs] at h; simp at h
    | some a' =>
      rw [hs] at h; simp only [Option.bind_some] at h
      have hsp : ∃ p', stepP (a, p) = some (a', p') := by
        unfold stepP; unfold step at hs
        cases hc : coyote a.state a.head with
        | none => rw [hc] at hs; simp at hs
        | some tr =>
          rw [hc] at hs; simp only [Option.map_some, Option.some.injEq] at hs
          subst hs; exact ⟨_, rfl⟩
      rcases hsp with ⟨p', hp'⟩
      rcases ih a' b p' h with ⟨q, hq⟩
      exact ⟨q, by simp [runP, hp', hq]⟩

private def cp : Fin 32 → List Sym
  | ⟨0, _⟩ => [s1, s2, s2, s2, s2, s1, s2, s1, s2]
  | ⟨1, _⟩ => [s1, s1, s2, s2, s2, s1, s1, s2, s2]
  | ⟨2, _⟩ => [s1, s2, s1, s1, s2, s1, s1, s2, s2]
  | ⟨3, _⟩ => [s1, s1, s1, s2, s1, s2, s2, s2, s2]
  | ⟨4, _⟩ => [s1, s2, s2, s1, s2, s1, s1, s1, s2]
  | ⟨5, _⟩ => [s1, s1, s2, s1, s1, s2, s1, s1, s2]
  | ⟨6, _⟩ => [s1, s2, s1, s2, s1, s2, s1, s1, s2]
  | ⟨7, _⟩ => [s1, s1, s1, s1, s2, s2, s1, s1, s2]
  | ⟨8, _⟩ => [s1, s2, s2, s2, s2, s2, s1, s2, s1]
  | ⟨9, _⟩ => [s1, s1, s2, s2, s2, s2, s1, s1, s2]
  | ⟨10, _⟩ => [s1, s2, s1, s1, s2, s2, s1, s1, s2]
  | ⟨11, _⟩ => [s1, s1, s1, s2, s1, s1, s2, s1, s2]
  | ⟨12, _⟩ => [s1, s2, s2, s1, s2, s2, s2, s1, s1]
  | ⟨13, _⟩ => [s1, s1, s2, s1, s1, s1, s2, s1, s1]
  | ⟨14, _⟩ => [s1, s2, s1, s2, s1, s1, s2, s1, s1]
  | ⟨15, _⟩ => [s1, s1, s1, s1, s2, s1, s2, s1, s1]
  | ⟨16, _⟩ => [s1, s2, s2, s2, s2, s1, s1, s2, s1]
  | ⟨17, _⟩ => [s1, s1, s2, s2, s2, s1, s2, s1, s2]
  | ⟨18, _⟩ => [s1, s2, s1, s1, s2, s1, s2, s1, s2]
  | ⟨19, _⟩ => [s1, s1, s1, s2, s1, s2, s1, s2, s1]
  | ⟨20, _⟩ => [s1, s2, s2, s1, s2, s1, s2, s1, s2]
  | ⟨21, _⟩ => [s1, s1, s2, s1, s1, s2, s2, s1, s2]
  | ⟨22, _⟩ => [s1, s2, s1, s2, s1, s2, s2, s1, s2]
  | ⟨23, _⟩ => [s1, s1, s1, s1, s2, s2, s2, s1, s2]
  | ⟨24, _⟩ => [s1, s2, s2, s2, s2, s2, s2, s1, s1]
  | ⟨25, _⟩ => [s1, s1, s2, s2, s2, s2, s2, s1, s2]
  | ⟨26, _⟩ => [s1, s2, s1, s1, s2, s2, s2, s1, s2]
  | ⟨27, _⟩ => [s1, s1, s1, s2, s1, s1, s1, s1, s2]
  | ⟨28, _⟩ => [s1, s2, s2, s1, s2, s2, s1, s2, s1]
  | ⟨29, _⟩ => [s1, s1, s2, s1, s1, s1, s1, s2, s1]
  | ⟨30, _⟩ => [s1, s2, s1, s2, s1, s1, s1, s2, s1]
  | ⟨31, _⟩ => [s1, s1, s1, s1, s2, s1, s1, s2, s1]
  | ⟨_ + 32, h⟩ => absurd h (by omega)

private def ca : Fin 32 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => false
  | ⟨4, _⟩ => false
  | ⟨5, _⟩ => false
  | ⟨6, _⟩ => false
  | ⟨7, _⟩ => true
  | ⟨8, _⟩ => false
  | ⟨9, _⟩ => false
  | ⟨10, _⟩ => false
  | ⟨11, _⟩ => false
  | ⟨12, _⟩ => false
  | ⟨13, _⟩ => false
  | ⟨14, _⟩ => false
  | ⟨15, _⟩ => false
  | ⟨16, _⟩ => true
  | ⟨17, _⟩ => false
  | ⟨18, _⟩ => true
  | ⟨19, _⟩ => true
  | ⟨20, _⟩ => false
  | ⟨21, _⟩ => false
  | ⟨22, _⟩ => false
  | ⟨23, _⟩ => false
  | ⟨24, _⟩ => true
  | ⟨25, _⟩ => false
  | ⟨26, _⟩ => false
  | ⟨27, _⟩ => true
  | ⟨28, _⟩ => false
  | ⟨29, _⟩ => false
  | ⟨30, _⟩ => false
  | ⟨31, _⟩ => true
  | ⟨_ + 32, h⟩ => absurd h (by omega)

private def cpot : Fin 32 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 3
  | ⟨7, _⟩ => 4
  | ⟨8, _⟩ => 1
  | ⟨9, _⟩ => 2
  | ⟨10, _⟩ => 3
  | ⟨11, _⟩ => 4
  | ⟨12, _⟩ => 5
  | ⟨13, _⟩ => 6
  | ⟨14, _⟩ => 7
  | ⟨15, _⟩ => 8
  | ⟨16, _⟩ => 9
  | ⟨17, _⟩ => 6
  | ⟨18, _⟩ => 7
  | ⟨19, _⟩ => 4
  | ⟨20, _⟩ => 1
  | ⟨21, _⟩ => 2
  | ⟨22, _⟩ => 3
  | ⟨23, _⟩ => 4
  | ⟨24, _⟩ => 5
  | ⟨25, _⟩ => 2
  | ⟨26, _⟩ => 3
  | ⟨27, _⟩ => 4
  | ⟨28, _⟩ => 1
  | ⟨29, _⟩ => 2
  | ⟨30, _⟩ => 3
  | ⟨31, _⟩ => 4
  | ⟨_ + 32, h⟩ => absurd h (by omega)

private def cn (s : Fin 32) : Fin 32 := ⟨(s.val + 1) % 32, Nat.mod_lt _ (by omega)⟩

private theorem wub_pot_step (s : Fin 32) :
    (if ca s then 4 else 0) + cpot (cn s) = cpot s + 1 := by
  revert s; decide

private theorem va_le : ∀ (a : Nat) (w : List Sym), (visitAux a w).length ≤ w.length + 4 := by
  intro a w
  induction w generalizing a with
  | nil => simp [visitAux]
  | cons y rest ih =>
    cases rest with
    | nil =>
      unfold visitAux
      rcases dangerStep a y with _ | _ | _ | _ <;> simp
    | cons x t =>
      unfold visitAux
      rcases h : dangerStep a y with _ | _ | _ | _
      · have := ih 0; simp at this ⊢; omega
      · have := ih 1; simp at this ⊢; omega
      · have := ih 2; simp at this ⊢; omega
      · simp

private theorem wub_hi_step_ge (c c' : Config) (p q : Int)
    (h : stepP (c, p) = some (c', q)) : c.hiCell p ≤ c'.hiCell q := by
  rcases c with ⟨st, l, hd, r⟩
  cases st <;> cases hd <;> cases l <;> cases r <;>
    simp [stepP, coyote, move, Config.hiCell] at h ⊢ <;>
    rcases h with ⟨rfl, rfl⟩ <;> simp [Config.hiCell] <;> omega

private theorem wub_hi_runP_ge : ∀ k c c' p q,
    runP k (c, p) = some (c', q) → c.hiCell p ≤ c'.hiCell q := by
  intro k
  induction k with
  | zero => intro c c' p q h; simp [runP] at h; rcases h with ⟨rfl, rfl⟩; omega
  | succ k' ih =>
    intro c c' p q h
    simp only [runP] at h
    cases hs : stepP (c, p) with
    | none => rw [hs] at h; simp at h
    | some mid =>
      rcases mid with ⟨cm, pm⟩
      rw [hs] at h; simp only [Option.bind_some] at h
      exact Int.le_trans (wub_hi_step_ge c cm p pm hs) (ih cm c' pm q h)

private theorem wub_hi_mono (n1 n2 : Nat) (c1 c2 : Config) (p1 p2 : Int)
    (hle : n1 ≤ n2) (h1 : At n1 c1 p1) (h2 : At n2 c2 p2) : c1.hiCell p1 ≤ c2.hiCell p2 := by
  have hadd : n1 + (n2 - n1) = n2 := by omega
  have hrun := runP_of_at_add n1 (n2 - n1) c1 c2 p1 p2 h1 (hadd.symm ▸ h2)
  exact wub_hi_runP_ge (n2 - n1) c1 c2 p1 p2 hrun

private theorem tw_p9 (s : Fin 32) (r0 : Sym) (rtail : List Sym) (hr0 : r0 ≠ s0) :
    (tickWord (cp s ++ r0 :: rtail)).take 9 = cp (cn s) ∧
    (ca s = false → (tickWord (cp s ++ r0 :: rtail)).length = (cp s ++ r0 :: rtail).length) ∧
    (tickWord (cp s ++ r0 :: rtail)).length ≤ (cp s ++ r0 :: rtail).length + 4 := by
  match s with
  | ⟨0, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨1, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨2, _⟩ =>
    simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
    exact va_le _ (r0 :: rtail)
  | ⟨3, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨4, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨5, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨6, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨7, _⟩ =>
    simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
    exact va_le _ (r0 :: rtail)
  | ⟨8, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨9, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨10, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨11, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨12, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨13, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨14, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨15, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨16, _⟩ =>
    simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
    exact va_le _ (r0 :: rtail)
  | ⟨17, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨18, _⟩ =>
    simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
    exact va_le _ (r0 :: rtail)
  | ⟨19, _⟩ =>
    simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
    exact va_le _ (r0 :: rtail)
  | ⟨20, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨21, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨22, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨23, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨24, _⟩ =>
    simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
    exact va_le _ (r0 :: rtail)
  | ⟨25, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨26, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨27, _⟩ =>
    simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
    exact va_le _ (r0 :: rtail)
  | ⟨28, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨29, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨30, _⟩ =>
    cases r0 <;> first | exact absurd rfl hr0 | simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
  | ⟨31, _⟩ =>
    simp [cp, ca, cn, tickWord, visitWord, visitAux, cStep, dangerStep, scanMid, scanLast, flipSym]
    exact va_le _ (r0 :: rtail)
  | ⟨_ + 32, h⟩ => exact absurd h (by omega)

private def wchk : Nat → Nat → Config → Bool
  | 0, _, _ => true
  | fuel + 1, k, c =>
    decide (c.width ^ 2 ≤ 2 * k + 39) &&
    match step coyote c with
    | none => true
    | some c' => wchk fuel (k + 1) c'

private theorem wub_check_loop_sound : ∀ fuel k c,
    wchk fuel k c = true →
    ∀ j < fuel, ∀ d, run coyote j c = some d → d.width ^ 2 ≤ 2 * (k + j) + 39 := by
  intro fuel
  induction fuel with
  | zero => intro k c _ j hj; omega
  | succ fuel' ih =>
    intro k c hchk j hj d hrun
    simp only [wchk, Bool.and_eq_true, decide_eq_true_eq] at hchk
    cases j with
    | zero => simp [run] at hrun; subst hrun; simpa using hchk.1
    | succ j' =>
      simp only [run] at hrun
      cases hs : step coyote c with
      | none => rw [hs] at hrun; simp at hrun
      | some c' =>
        rw [hs] at hrun hchk; simp only [Option.bind_some] at hrun
        have := ih (k + 1) c' hchk.2 j' (by omega) d hrun
        omega

private theorem wub_run_add : ∀ a b c c1, run coyote a c = some c1 → run coyote (a + b) c = run coyote b c1 := by
  intro a
  induction a with
  | zero => intro b c c1 h; simp [run] at h; subst h; simp
  | succ a' ih =>
    intro b c c1 h
    simp only [Nat.succ_add, run] at h ⊢
    cases hs : step coyote c with
    | none => rw [hs] at h; simp at h
    | some c' => rw [hs] at h; simp only [Option.bind_some] at h ⊢; exact ih b c' c1 h

private theorem wchkc (k a : Nat) (ck : Config)
    (hrun_k : run coyote k init = some ck)
    (hchk : wchk a k ck = true)
    (n : Nat) (h1 : k ≤ n) (h2 : n < k + a) (c : Config) (hrun : run coyote n init = some c) :
    c.width ^ 2 ≤ 2 * n + 39 := by
  have hsplit : n = k + (n - k) := by omega
  rw [hsplit, wub_run_add k (n - k) init ck hrun_k] at hrun
  have := wub_check_loop_sound a k ck hchk (n - k) (by omega) c hrun
  omega

private theorem wub_early (n : Nat) (hn : n ≤ 1383) (c : Config) (hrun : run coyote n init = some c) :
    c.width ^ 2 ≤ 2 * n + 39 := by
  let c200 : Config := ⟨A, [s1, s1, s1, s2, s1, s1, s2, s1, s2, s1, s2, s1, s2, s1], s1, [s2, s1, s1, s2, s2]⟩
  let c400 : Config := ⟨A, [s2, s1], s1, [s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s2, s1, s1, s1, s2, s2, s2, s1, s2, s1, s1, s2, s2]⟩
  let c600 : Config := ⟨C, [s1, s2, s1, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1], s2, [s0, s1, s1, s1, s2, s1, s1, s2, s2]⟩
  let c800 : Config := ⟨C, [s1, s2, s1, s2, s1], s2, [s0, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s2, s2, s2, s1, s1, s1, s1, s2, s1, s2, s2, s2, s2, s1, s1, s2, s2]⟩
  let c1000 : Config := ⟨A, [s2, s1, s2, s1, s2, s1], s0, [s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s1, s2, s1, s2, s1, s1, s1, s2, s1, s2, s2, s2, s2, s1, s1, s2, s2]⟩
  let c1200 : Config := ⟨A, [s1, s2, s1, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1], s0, [s1, s1, s1, s2, s1, s2, s2, s2, s2, s1, s1, s2, s2]⟩
  have hr200 : run coyote 200 init = some c200 := by decide
  have hr400 : run coyote 400 init = some c400 := by
    have : run coyote 200 c200 = some c400 := by decide
    simpa [wub_run_add 200 200 init c200 hr200] using this
  have hr600 : run coyote 600 init = some c600 := by
    have : run coyote 200 c400 = some c600 := by decide
    simpa [wub_run_add 400 200 init c400 hr400] using this
  have hr800 : run coyote 800 init = some c800 := by
    have : run coyote 200 c600 = some c800 := by decide
    simpa [wub_run_add 600 200 init c600 hr600] using this
  have hr1000 : run coyote 1000 init = some c1000 := by
    have : run coyote 200 c800 = some c1000 := by decide
    simpa [wub_run_add 800 200 init c800 hr800] using this
  have hr1200 : run coyote 1200 init = some c1200 := by
    have : run coyote 200 c1000 = some c1200 := by decide
    simpa [wub_run_add 1000 200 init c1000 hr1000] using this
  by_cases h200 : n < 200
  · exact wchkc 0 200 init rfl (by decide) n (by omega) h200 c hrun
  · by_cases h400 : n < 400
    · exact wchkc 200 200 c200 hr200 (by decide) n (by omega) h400 c hrun
    · by_cases h600 : n < 600
      · exact wchkc 400 200 c400 hr400 (by decide) n (by omega) h600 c hrun
      · by_cases h800 : n < 800
        · exact wchkc 600 200 c600 hr600 (by decide) n (by omega) h800 c hrun
        · by_cases h1000 : n < 1000
          · exact wchkc 800 200 c800 hr800 (by decide) n (by omega) h1000 c hrun
          · by_cases h1200 : n < 1200
            · exact wchkc 1000 200 c1000 hr1000 (by decide) n (by omega) h1200 c hrun
            · exact wchkc 1200 184 c1200 hr1200 (by decide) n (by omega) (by omega) c hrun

set_option maxRecDepth 4096 in
private theorem wub_at_1382 : At 1382 ⟨A, [s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1], s0, [s1, s2, s2, s2, s2, s1, s2, s1, s2, s1, s1, s1, s2, s1, s1, s2, s2]⟩ 0 := by
  have h0 : At 0 ⟨A, [], s0, []⟩ 0 := rfl
  have h200 : At 200 ⟨A, [s1, s1, s1, s2, s1, s1, s2, s1, s2, s1, s2, s1, s2, s1], s1, [s2, s1, s1, s2, s2]⟩ (6) := at_add 0 200 _ _ (0) (6) h0 (by decide)
  have h400 : At 400 ⟨A, [s2, s1], s1, [s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s2, s1, s1, s1, s2, s2, s2, s1, s2, s1, s1, s2, s2]⟩ (-10) := at_add 200 200 _ _ (6) (-10) h200 (by decide)
  have h600 : At 600 ⟨C, [s1, s2, s1, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1], s2, [s0, s1, s1, s1, s2, s1, s1, s2, s2]⟩ (4) := at_add 400 200 _ _ (-10) (4) h400 (by decide)
  have h800 : At 800 ⟨C, [s1, s2, s1, s2, s1], s2, [s0, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s2, s2, s2, s1, s1, s1, s1, s2, s1, s2, s2, s2, s2, s1, s1, s2, s2]⟩ (-14) := at_add 600 200 _ _ (4) (-14) h600 (by decide)
  have h1000 : At 1000 ⟨A, [s2, s1, s2, s1, s2, s1], s0, [s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s1, s2, s1, s2, s1, s1, s1, s2, s1, s2, s2, s2, s2, s1, s1, s2, s2]⟩ (-16) := at_add 800 200 _ _ (-14) (-16) h800 (by decide)
  have h1200 : At 1200 ⟨A, [s1, s2, s1, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1], s0, [s1, s1, s1, s2, s1, s2, s2, s2, s2, s1, s1, s2, s2]⟩ (4) := at_add 1000 200 _ _ (-16) (4) h1000 (by decide)
  have h1382 : At 1382 ⟨A, [s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1], s0, [s1, s2, s2, s2, s2, s1, s2, s1, s2, s1, s1, s1, s2, s1, s1, s2, s2]⟩ (0) := at_add 1200 182 _ _ (4) (0) h1200 (by decide)
  exact h1382

private theorem wub_at_1383 : At 1383 ⟨B, [s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1, s2, s1], s1, [s2, s2, s2, s2, s1, s2, s1, s2, s1, s1, s1, s2, s1, s1, s2, s2]⟩ 1 :=
  at_add 1382 1 _ _ 0 1 wub_at_1382 rfl

private theorem wub_quad_bound (k : Nat) : (3 * k + 9) ^ 2 ≤ 3 * (2 * k) ^ 2 + 777 := by
  have hsq : ∀ x, x ^ 2 = x * x := Nat.pow_two
  have h1 : (3 * k + 9) ^ 2 = 9 * (k * k) + 54 * k + 81 := by
    rw [hsq, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have hm1 : 3 * k * (3 * k) = 9 * (k * k) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm k 3 k, ← Nat.mul_assoc]
    have hm2 : 3 * k * 9 = 27 * k := by rw [Nat.mul_right_comm]
    have hm3 : 9 * (3 * k) = 27 * k := by rw [← Nat.mul_assoc]
    rw [hm1, hm2, hm3]; omega
  have h2 : 3 * (2 * k) ^ 2 = 12 * (k * k) := by
    rw [hsq]
    have hm : 2 * k * (2 * k) = 4 * (k * k) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm k 2 k, ← Nat.mul_assoc]
    rw [hm, ← Nat.mul_assoc]
  rw [h1, h2]
  by_cases hk : k ≤ 18
  · have hkk : k * k ≥ 0 := Nat.zero_le _
    have : 54 * k ≤ 972 := by omega
    have hdiff : 54 * k ≤ 3 * (k * k) + 696 := by
      have : ∀ j ≤ 18, 54 * j ≤ 3 * (j * j) + 696 := by decide
      exact this k hk
    omega
  · have hge19 : 19 ≤ k := by omega
    have h54 : 54 * k ≤ 3 * (k * k) := by
      have h18k : 18 * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      have h3 : 3 * (18 * k) = 54 * k := by rw [← Nat.mul_assoc]
      rw [← h3]; exact Nat.mul_le_mul_left 3 h18k
    omega

private theorem wub_cycle_step (n0 : Nat) (d0 b0 : Config) (s : Fin 32)
    (hge : 1383 ≤ n0) (hd0 : At (n0 - 1) d0 0) (hb0 : At n0 b0 1) (hb0B : b0.state = B)
    (hL_even : (b0.left.length - 1) % 2 = 0)
    (hL_ge : 26 ≤ b0.left.length - 1)
    (hh_ge : 10 ≤ b0.right.length + 1)
    (hpref : (b0.head :: b0.right).take 9 = cp s)
    (hpot : (b0.right.length + 1) + cpot s ≤ (b0.left.length - 1) / 2 + 5)
    (hn0_lb : 3 * (b0.left.length - 1) ^ 2 + 738 ≤ 2 * n0) :
    ∀ n c p, n0 ≤ n → At n c p →
      (c.width ^ 2 ≤ 2 * n + 39) ∨
      (∃ n1 d1 b1, n0 < n1 ∧ n1 ≤ n ∧ At (n1 - 1) d1 0 ∧ At n1 b1 1 ∧ b1.state = B ∧
        (b1.left.length - 1) % 2 = 0 ∧
        26 ≤ b1.left.length - 1 ∧
        10 ≤ b1.right.length + 1 ∧
        (b1.head :: b1.right).take 9 = cp (cn s) ∧
        (b1.right.length + 1) + cpot (cn s) ≤ (b1.left.length - 1) / 2 + 5 ∧
        3 * (b1.left.length - 1) ^ 2 + 738 ≤ 2 * n1) := by
  intro n c p hle hat
  have hstep_d0 : stepP (d0, 0) = some (b0, 1) := by
    have := runP_of_at_add (n0 - 1) 1 d0 b0 0 1 hd0 (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n0)] using hb0)
    simpa [runP] using this
  have hbl_ge1 : 1 ≤ b0.left.length := by
    cases d0 with
    | mk st l x r =>
      cases st <;> cases x <;> cases l <;> cases r <;> simp [stepP, coyote, move] at hstep_d0
      all_goals
        first
        | (rcases hstep_d0 with ⟨_, hpos⟩; omega)
        | (rcases hstep_d0 with ⟨rfl, _⟩; simp)
  let L := b0.left.length - 1
  have hn0_L : 3 * L ^ 2 + 738 ≤ 2 * n0 := hn0_lb
  let h := b0.right.length + 1
  have hL_eq : L = 2 * (L / 2) := by omega
  have hzf : ∀ z ∈ (b0.head :: b0.right), z ≠ s0 :=
    EntryWordsZeroFree (n0 - 1) b0 d0 hd0
      (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n0)] using hb0) hb0B (by omega)
  by_cases hdang : Dangerous (b0.head :: b0.right)
  · have hdl : dangerRun (b0.head :: b0.right).dropLast ≤ 2 := by
      have h2 : dangerRun (b0.head :: b0.right) = 2 := hdang
      have hne : b0.head :: b0.right ≠ [] := by simp
      have : ∀ (l : List Sym), l ≠ [] → ∃ u' x, l = u' ++ [x] := by
        intro l; induction l with
        | nil => intro h; exact absurd rfl h
        | cons a tl ih =>
          intro _; cases tl with
          | nil => exact ⟨[], a, rfl⟩
          | cons b tl' => rcases ih (by simp) with ⟨u', x, h⟩; exact ⟨a :: u', x, by simp [h]⟩
      rcases this (b0.head :: b0.right) hne with ⟨u', x, heq⟩
      rw [heq] at h2 ⊢
      have hdl_eq : (u' ++ [x]).dropLast = u' := by simp [List.dropLast]
      rw [hdl_eq]
      have hstep : dangerRun (u' ++ [x]) = dangerStep (dangerRun u') x := by
        simp [dangerRun]
      rw [hstep] at h2
      cases hu : dangerRun u' with
      | zero => omega
      | succ k => cases k with | zero => omega | succ k2 => cases k2 with | zero => omega | succ k3 =>
        rw [hu] at h2; cases x <;> simp [dangerStep] at h2
    rcases ScanReach (b0.head :: b0.right) [] hzf hdl with ⟨k, hrunk, hstayk⟩
    simp only [scanCfg, List.append_nil, List.headD_cons, List.tail_cons] at hrunk hstayk
    have hhalt : stepP (scanCfg (b0.head :: b0.right) [], ((b0.head :: b0.right).length : Int) + 1) = none := by
      have h2 : dangerRun (b0.head :: b0.right) = 2 := hdang
      simp [scanCfg, scanState, h2, stepP, coyote, move]
    have hframe := RunFrame k B b0.head b0.right b0.left (scanCfg (b0.head :: b0.right) [])
      (((b0.head :: b0.right).length : Int) + 1) hrunk hstayk
    have hb0_eq : b0 = ⟨B, b0.left, b0.head, b0.right⟩ := by cases b0; simp only at hb0B; subst hb0B; rfl
    rw [← hb0_eq] at hframe
    have hhalt_full : stepP (⟨(scanCfg (b0.head :: b0.right) []).state,
        (scanCfg (b0.head :: b0.right) []).left ++ b0.left,
        (scanCfg (b0.head :: b0.right) []).head,
        (scanCfg (b0.head :: b0.right) []).right⟩,
        (((b0.head :: b0.right).length : Int) + 1)) = none := by
      unfold stepP at hhalt ⊢
      cases hcoy : coyote (scanCfg (b0.head :: b0.right) []).state (scanCfg (b0.head :: b0.right) []).head with
      | none => simp
      | some tr => rw [hcoy] at hhalt; simp at hhalt
    have hn_le : n ≤ n0 + k := by
      apply Classical.byContradiction; intro hgt
      have hrun_n := runP_of_at_add n0 (n - n0) b0 c 1 p hb0 (by rwa [Nat.add_sub_of_le hle])
      rw [show n - n0 = k + 1 + (n - n0 - k - 1) by omega,
          rp_add, rp_add, hframe] at hrun_n
      simp only [Option.bind_some, runP] at hrun_n
      rw [hhalt_full] at hrun_n
      simp at hrun_n
    have hat_k := at_add n0 k b0 _ 1 _ hb0 hframe
    have hw_le := wm n (n0 + k) c _ p _ hn_le hat hat_k
    have hw_k : (⟨(scanCfg (b0.head :: b0.right) []).state,
        (scanCfg (b0.head :: b0.right) []).left ++ b0.left,
        (scanCfg (b0.head :: b0.right) []).head,
        (scanCfg (b0.head :: b0.right) []).right⟩ : Config).width ≤ 3 * (L / 2) + 9 := by
      simp [Config.width, scanCfg, sol]
      omega
    have hw_bound : c.width ≤ 3 * (L / 2) + 9 := Nat.le_trans hw_le hw_k
    have hsq1 : c.width ^ 2 ≤ (3 * (L / 2) + 9) ^ 2 := Nat.pow_le_pow_left hw_bound 2
    have hq := wub_quad_bound (L / 2)
    have hL2 : 2 * (L / 2) = L := by omega
    rw [hL2] at hq
    left; omega
  · -- Non-dangerous: run full cycle to n1!
    have hndang : ¬ Dangerous (b0.head :: b0.right) := hdang
    rcases VisitWordCorrect (b0.head :: b0.right) hzf hndang with ⟨mB, v0', hrunmB, hstaymB, _⟩
    simp only [List.headD_cons, List.tail_cons] at hrunmB hstaymB
    have hmB_pos : 1 ≤ mB := by
      cases mB with | zero => simp [runP] at hrunmB | succ _ => omega
    have hv0_ex : ∃ u0 v0, At (n0 + mB - 1) u0 1 ∧ At (n0 + mB) v0 0 ∧ v0.left.length = L := by
      have hsp : mB = (mB - 1) + 1 := by omega
      rw [hsp, rp_add] at hrunmB
      cases hprev : runP (mB - 1) (⟨B, [], b0.head, b0.right⟩, 1) with
      | none => rw [hprev] at hrunmB; simp at hrunmB
      | some cm =>
        rcases cm with ⟨cm_c, cm_p⟩
        rw [hprev] at hrunmB
        have hst_cm : stepP (cm_c, cm_p) = some (v0', 0) := by
          simp only [Option.bind_some, runP] at hrunmB
          cases hs : stepP (cm_c, cm_p) with
          | none => rw [hs] at hrunmB; simp at hrunmB
          | some xy => rw [hs] at hrunmB; simpa [runP] using hrunmB
        have hcm_p : cm_p = 1 := by
          have hge1 := hstaymB (mB - 1) (by omega) cm_c cm_p hprev
          have hdp := stepP_pos cm_c v0' cm_p 0 hst_cm
          omega
        subst hcm_p
        have hlen0 : cm_c.left.length = 0 := by
          have := left_len_run_at (mB - 1) B b0.head b0.right 1 cm_c 1
            hprev (fun j hj d e hd => hstaymB j (by omega) d e hd)
          simpa using this
        have hcm_nil : cm_c.left = [] := List.eq_nil_of_length_eq_zero hlen0
        have hfr := RunFrame (mB - 1) B b0.head b0.right b0.left cm_c 1
          hprev (fun j hj d e hd => hstaymB j (by omega) d e hd)
        have hb0_eq : b0 = ⟨B, b0.left, b0.head, b0.right⟩ := by cases b0; simp only at hb0B; subst hb0B; rfl
        rw [← hb0_eq] at hfr
        have hu0 : At (n0 + mB - 1) ⟨cm_c.state, cm_c.left ++ b0.left, cm_c.head, cm_c.right⟩ 1 := by
          have := at_add n0 (mB - 1) b0 _ 1 1 hb0 hfr
          have heq : n0 + mB - 1 = n0 + (mB - 1) := by omega
          rwa [heq]
        have hst_full : ∃ v0, stepP (⟨cm_c.state, cm_c.left ++ b0.left, cm_c.head, cm_c.right⟩, 1) = some (v0, 0) ∧
            v0.left.length = L := by
          cases cm_c with
          | mk st l x r =>
            simp only at hcm_nil; subst hcm_nil
            cases hbl_eq : b0.left with
            | nil => rw [hbl_eq] at hbl_ge1; simp at hbl_ge1
            | cons bl0 bls =>
              cases st <;> cases x <;> simp [stepP, coyote, move] at hst_cm ⊢
              all_goals
                first
                | (rcases hst_cm with ⟨_, hpos⟩; omega)
                | (simp [L, hbl_eq])
        rcases hst_full with ⟨v0, hv0_st, hv0_len⟩
        have hv0_at : At (n0 + mB) v0 0 := by
          have := at_add (n0 + mB - 1) 1 _ v0 1 0 hu0 (by simpa [runP] using hv0_st)
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ n0 + mB)] using this
        exact ⟨_, v0, hu0, hv0_at, hv0_len⟩
    rcases hv0_ex with ⟨u0, v0, hu0, hv0, hv0_len⟩
    have hv0A : v0.state = A := ExitInA (n0 + mB - 1) v0 u0 hu0
      (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n0 + mB)] using hv0)
    have hrun_full : runP mB (b0, 1) = some (v0, 0) := runP_of_at_add n0 mB b0 v0 1 0 hb0 hv0
    have hstay_full : ∀ j < mB, ∀ d e, runP j (b0, 1) = some (d, e) → 1 ≤ e := by
      intro j hj d e hd
      cases hjm : runP j (⟨B, [], b0.head, b0.right⟩, 1) with
      | none =>
        have hsp : mB = j + (mB - j) := by omega
        rw [hsp, rp_add, hjm] at hrunmB; simp at hrunmB
      | some de' =>
        have hfr' := RunFrame j B b0.head b0.right b0.left de'.1 de'.2 hjm
          (fun i hi f q hf => hstaymB i (by omega) f q hf)
        have hb0_eq : b0 = ⟨B, b0.left, b0.head, b0.right⟩ := by cases b0; simp only at hb0B; subst hb0B; rfl
        rw [← hb0_eq] at hfr'
        rw [hfr'] at hd; injection hd with hp'; cases hp'
        exact hstaymB j hj de'.1 de'.2 hjm
    have hv0_s1 : v0.head = s1 := by
      have hb0_left_s1 : ∃ L0, b0.left = s1 :: L0 := by
        cases d0 with
        | mk st l x r =>
          cases st <;> cases x <;> cases l <;> cases r <;> simp [stepP, coyote, move] at hstep_d0
          all_goals
            first
            | (rcases hstep_d0 with ⟨_, hpos⟩; omega)
            | (rcases hstep_d0 with ⟨rfl, _⟩; simp at hb0B; try exact ⟨_, rfl⟩)
      rcases hb0_left_s1 with ⟨L0, hbl0⟩
      exact czp mB b0 v0 0 s1 L0 (by simp [hbl0]) hrun_full hstay_full
    have hv0_R : v0.right ≠ [] := rnez (n0 + mB) v0 hv0 (by omega)
    have hbv_v0 : BVisit (b0.head :: b0.right) v0.right :=
      bvisit_of_machine n0 mB b0 v0 hb0B hb0 hv0
        (fun i hi f q hat => hstay_full i hi f q (runP_of_at_add n0 i b0 f 1 q hb0 hat))
    have hv0_vw : v0.right = visitWord (b0.head :: b0.right) :=
      BVisitDeterministic (b0.head :: b0.right) v0.right (visitWord (b0.head :: b0.right))
        hbv_v0 (VisitWordCorrect (b0.head :: b0.right) hzf hndang)
    rcases ts1 (n0 + mB) v0 hv0 hv0A hv0_s1 hv0_R with
      ⟨_, e1, c1, L1, _, _, he1, hc1, hc1C, hc1_l, hL1_len, hc1_word, _⟩
    rw [hv0_len] at he1 hc1 hL1_len
    have hc1_shape := EntryShape (n0 + mB + 3 * L + 2) c1 e1 he1 hc1 (by omega)
    rcases hc1_shape with hB | ⟨_, hc1_s2, hc1_rne, hc1_rsym⟩
    · rw [hc1C] at hB; cases hB
    · cases hc1_r : c1.right with
      | nil => contradiction
      | cons y1 r1 =>
        have hy1ne : y1 ≠ s0 := by rw [Config.rightSym, hc1_r] at hc1_rsym; simpa using hc1_rsym
        have hc1_eq : c1 = ⟨C, s2 :: L1, s2, y1 :: r1⟩ := by
          cases c1; dsimp at hc1C hc1_l hc1_s2 hc1_r; subst hc1C hc1_l hc1_s2 hc1_r; rfl
        have h3 := runP_three_cVisit s2 L1 r1 y1 hy1ne 1
        let v1 : Config := ⟨A, L1, s2, s1 :: (if y1 = s1 then s2 else s1) :: r1⟩
        have hv1_at : At (n0 + mB + 3 * L + 6) v1 0 := by
          have := at_add (n0 + mB + 3 * L + 3) 3 c1 v1 1 0 hc1 (by rw [hc1_eq]; simpa [v1] using h3)
          simpa [Nat.add_assoc] using this
        have hv1_len : v1.left.length = L + 1 := hL1_len
        have hv1_tick : v1.right = tickWord (b0.head :: b0.right) := by
          have hvw_eq : visitWord (b0.head :: b0.right) = s2 :: y1 :: r1 := by
            rw [← hv0_vw, ← hc1_word, hc1_s2, hc1_r]
          simp only [v1, tickWord, hvw_eq, cStep, flipSym]
          cases y1 with
          | s0 => exact absurd rfl hy1ne
          | s1 => rfl
          | s2 => rfl
        rcases ts2 (n0 + mB + 3 * L + 6) v1 hv1_at rfl rfl (by simp [v1]) with
          ⟨_, d1, b1, _, _, hd1, hb1, hb1B, hb1_len, hb1_word, _⟩
        rw [hv1_len] at hd1 hb1 hb1_len
        let n1 := n0 + mB + 6 * L + 13
        have hb1_eq : n0 + mB + 3 * L + 6 + 3 * (L + 1) + 4 = n1 := by omega
        have hd1_eq : n0 + mB + 3 * L + 6 + 3 * (L + 1) + 3 = n1 - 1 := by omega
        rw [hb1_eq] at hb1
        rw [hd1_eq] at hd1
        have hb1_tick : b1.head :: b1.right = tickWord (b0.head :: b0.right) := by
          rw [hb1_word, hv1_tick]
        have hsplit : b0.head :: b0.right = cp s ++ (b0.head :: b0.right).drop 9 := by
          rw [← hpref, List.take_append_drop]
        have hdrop_ne : (b0.head :: b0.right).drop 9 ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          simp at hlen; omega
        cases hdrop : (b0.head :: b0.right).drop 9 with
        | nil => contradiction
        | cons r0 rtail =>
          rw [hdrop] at hsplit
          have hr0 : r0 ≠ s0 := by
            apply hzf r0
            rw [hsplit]; simp
          obtain ⟨hpref1, hdead1, hlen1⟩ := tw_p9 s r0 rtail hr0
          rw [← hsplit, ← hb1_tick] at hpref1 hdead1 hlen1
          have hb1_h_bound : (b1.right.length + 1) + cpot (cn s) ≤ (b1.left.length - 1) / 2 + 5 := by
            have hpstep := wub_pot_step s
            cases hal : ca s
            · have heq := hdead1 hal
              simp only [hal, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpstep
              simp only [List.length_cons] at heq
              omega
            · simp only [hal, ↓reduceIte] at hpstep
              simp only [List.length_cons] at hlen1
              omega
          have hb1_h_ge : 10 ≤ b1.right.length + 1 := by
            have hmono := wub_hi_mono n0 n1 b0 b1 1 1 (by omega) hb0 hb1
            simp [Config.hiCell] at hmono; omega
          have hn1_lb : 3 * (b1.left.length - 1) ^ 2 + 738 ≤ 2 * n1 := by
            have hL1 : b1.left.length - 1 = L + 2 := by omega
            rw [hL1]
            have hsq : (L + 2) ^ 2 = L ^ 2 + 4 * L + 4 := by
              simp [Nat.pow_two, Nat.add_mul, Nat.mul_add]; omega
            rw [hsq]; omega
          by_cases hlt_n1 : n < n1
          · -- Width at n is ≤ b1.width ≤ 3 * (L / 2) + 9!
            have hw_le := wm n n1 c b1 p 1 (by omega) hat hb1
            have hb1_w_le : b1.width ≤ 3 * (L / 2) + 9 := by
              have hL1 : b1.left.length - 1 = L + 2 := by omega
              simp [Config.width]; omega
            have hsq1 : c.width ^ 2 ≤ (3 * (L / 2) + 9) ^ 2 :=
              Nat.pow_le_pow_left (Nat.le_trans hw_le hb1_w_le) 2
            have hq := wub_quad_bound (L / 2)
            have hL2 : 2 * (L / 2) = L := by omega
            rw [hL2] at hq
            left; omega
          · right
            exact ⟨n1, d1, b1, by omega, by omega, hd1, hb1, hb1B,
              by omega, by omega, hb1_h_ge, hpref1, hb1_h_bound, hn1_lb⟩

private theorem wub_from_bvisit : ∀ (D : Nat) (n0 n : Nat) (d0 b0 c : Config) (p : Int) (s : Fin 32),
    n - n0 ≤ D → 1383 ≤ n0 → n0 ≤ n →
    At (n0 - 1) d0 0 → At n0 b0 1 → b0.state = B →
    (b0.left.length - 1) % 2 = 0 →
    26 ≤ b0.left.length - 1 →
    10 ≤ b0.right.length + 1 →
    (b0.head :: b0.right).take 9 = cp s →
    (b0.right.length + 1) + cpot s ≤ (b0.left.length - 1) / 2 + 5 →
    3 * (b0.left.length - 1) ^ 2 + 738 ≤ 2 * n0 →
    At n c p → c.width ^ 2 ≤ 2 * n + 39 := by
  intro D
  induction D with
  | zero =>
    intro n0 n d0 b0 c p s hD hge hle hd0 hb0 hb0B hLe hLg hhg hpr hpt hnl hat
    have heq : n = n0 := by omega
    subst heq
    have hce := (at_unique n c p b0 1 hat hb0).1
    subst hce
    have hw_le : c.width ≤ 3 * ((c.left.length - 1) / 2) + 9 := by
      simp [Config.width]; omega
    have hsq1 : c.width ^ 2 ≤ (3 * ((c.left.length - 1) / 2) + 9) ^ 2 :=
      Nat.pow_le_pow_left hw_le 2
    have hq := wub_quad_bound ((c.left.length - 1) / 2)
    have hL2 : 2 * ((c.left.length - 1) / 2) = c.left.length - 1 := by omega
    rw [hL2] at hq
    omega
  | succ D' ih =>
    intro n0 n d0 b0 c p s hD hge hle hd0 hb0 hb0B hLe hLg hhg hpr hpt hnl hat
    rcases wub_cycle_step n0 d0 b0 s hge hd0 hb0 hb0B hLe hLg hhg hpr hpt hnl n c p hle hat with
      hdone | hnext
    · exact hdone
    · rcases hnext with ⟨n1, d1, b1, hgt, hle1, hd1, hb1, hb1B, hLe1, hLg1, hhg1, hpr1, hpt1, hnl1⟩
      exact ih n1 n d1 b1 c p (cn s) (by omega) (by omega) hle1 hd1 hb1 hb1B
        hLe1 hLg1 hhg1 hpr1 hpt1 hnl1 hat

theorem WidthUpperBound : Targets.WidthUpperBound := by
  intro n c hrun
  by_cases h1383 : n ≤ 1383
  · exact wub_early n h1383 c hrun
  · rcases wlb_at_of_run n c hrun with ⟨p, hat⟩
    exact wub_from_bvisit (n - 1383) 1383 n _ _ c p (0 : Fin 32)
      (by omega) (by omega) (by omega) wub_at_1382 wub_at_1383 rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hat

end WilyCoyote.Solved
