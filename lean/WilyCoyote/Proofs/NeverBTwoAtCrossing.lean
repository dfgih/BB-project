import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.ReachableAt
import WilyCoyote.Proofs.RunFrameBack

/-! WC-110 at a late last crossing (step at least 6).  Once the head has made
    its last cell-0 to cell-1 crossing, a target `B,s2,[]` is impossible: a
    B-entry makes the visited word dangerous, and a C-entry either has no B at
    cell 1 in the next three steps or leaves the safe region at cell 0. -/

namespace WilyCoyote.Solved
open Sym St

theorem never_B_two_at_crossing (hBVD : Targets.BVisitDanger) (hEWZF : Targets.EntryWordsZeroFree)
    (hES : Targets.EntryShape) (hOAD : Targets.OrbitAvoidsDanger) :
    ∀ n c p m d e, At n c p → c.state = B → c.right = [] → c.head = s2 → 1 ≤ p →
      m < n → At m d 0 → At (m + 1) e 1 →
      (∀ j f q, m + 1 ≤ j → j < n → At j f q → 1 ≤ q) →
      False := by
  intro n c p m d e hc hcB hright hhead hp hm hd he hpos
  by_cases h6 : 6 ≤ m + 1
  ·
    have hm1 : m + 1 ≤ n := by omega
    have hc' : At (m + 1 + (n - (m + 1))) c p := by
      rwa [Nat.add_sub_of_le hm1]
    have hrun_seg : runP (n - (m + 1)) (e, 1) = some (c, p) := by
      exact runP_of_at_add (m + 1) (n - (m + 1)) e c 1 p he hc'
    have hsafe_seg : ∀ j ≤ n - (m + 1), ∀ f q, runP j (e, 1) = some (f, q) → 1 ≤ q := by
      intro j hj f q hjrun
      have hat : At (m + 1 + j) f q := at_add (m + 1) j e f 1 q he hjrun
      by_cases hjEq : m + 1 + j = n
      · have hu := at_unique n f q c p (by rwa [hjEq] at hat) hc
        rcases hu with ⟨_, hqp⟩
        rw [hqp]
        exact hp
      · have hjlt : m + 1 + j < n := by omega
        exact hpos (m + 1 + j) f q (by omega) hjlt hat
    have hentry := entry_shape_apply hES m e d hd he h6
    rcases hentry with hBentry | hC'
    · have hz : ∀ y ∈ e.head :: e.right, y ≠ s0 := hEWZF m e d hd he hBentry (by omega)
      have hecfg : e = ⟨B, e.left, e.head, e.right⟩ := by
        rcases e with ⟨es, el, ex, er⟩
        simp at hBentry
        subst es
        rfl
      rw [hecfg] at hrun_seg hsafe_seg
      have hdan := b_visit_danger_with_left hBVD (n - (m + 1)) e.head e.right e.left c p
        hz hrun_seg hsafe_seg hcB hright hhead
      exact hOAD m e d hd he hBentry hdan
    · rcases hC' with ⟨hCe, hchead, hright_ne, hrsym⟩
      rcases hrightEq : e.right with _ | ⟨b, r⟩
      · exact hright_ne hrightEq
      · have hb0 : b ≠ s0 := by
          rcases e with ⟨es, el, ex, er⟩
          simp at hrightEq hrsym
          subst er
          rw [rightSym_cons] at hrsym
          exact hrsym
        by_cases hsmall : n ≤ m + 3
        · have hjle : n - (m + 1) ≤ 3 := by omega
          have hat : At (m + 1 + (n - (m + 1))) c p := hc'
          have hno := c_visit_no_B_safe m d e b r hd he hCe hchead hrightEq hb0
            (n - (m + 1)) c p hjle hat hp
          exact hno hcB
        · rcases c_visit_three_zero m d e b r hd he hCe hchead hrightEq hb0 with ⟨f, hrun3, hf⟩
          have hat3 : At (m + 1 + 3) f 0 := at_add (m + 1) 3 e f 1 0 he hrun3
          by_cases heqN : m + 1 + 3 = n
          · have hu := at_unique n f 0 c p (by rwa [heqN] at hat3) hc
            rcases hu with ⟨_, h0p⟩
            omega
          · have hlt : m + 1 + 3 < n := by omega
            have hbad := hpos (m + 1 + 3) f 0 (by omega) hlt hat3
            omega

  · have hmle : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hmle with rfl | rfl | rfl | rfl | rfl
    · -- crossing at step 1: entry is B,s0; it leaves the safe region immediately
      have hu := at_unique 1 e 1 ⟨B, [s1], s0, []⟩ 1 he at_one_init
      rcases hu with ⟨heq, hpq⟩
      cases heq
      by_cases hn1 : n = 1
      · subst n
        unfold At at hc
        rw [at_one_init] at hc
        injection hc with hcf
        cases hcf
        simp at hhead
      · by_cases hn2 : n = 2
        · subst n
          have hu2 := at_unique 2 c p ⟨A, [], s1, [s2]⟩ 0 hc at_two_init
          rcases hu2 with ⟨hcf, hpq2⟩
          cases hcf
          simp at hcB
        · have hn3 : 2 < n := by omega
          have hbad := hpos 2 ⟨A, [], s1, [s2]⟩ 0 (by omega) hn3 at_two_init
          omega
    · -- crossing at step 2: entry config is at cell 0, not cell 1
      have hu := at_unique 2 e 1 ⟨A, [], s1, [s2]⟩ 0 he at_two_init
      rcases hu with ⟨heq, hpq⟩
      cases heq
      omega
    · have hu := at_unique 3 e 1 ⟨A, [], s0, [s2, s2]⟩ (-1) he at_three_init
      rcases hu with ⟨heq, hpq⟩
      cases heq
      omega
    · have hu := at_unique 4 e 1 ⟨B, [s1], s2, [s2]⟩ 0 he at_four_init
      rcases hu with ⟨heq, hpq⟩
      cases heq
      omega
    · -- crossing at step 5: C,s2 with empty right; explicit computation up to step 10
      have hu := at_unique 5 e 1 ⟨C, [s2, s1], s2, []⟩ 1 he at_five_init
      rcases hu with ⟨heq, hpq⟩
      cases heq
      have hn_le : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ 10 < n := by omega
      rcases hn_le with rfl | rfl | rfl | rfl | rfl | rfl | hngt
      · unfold At at hc
        rw [at_five_init] at hc
        injection hc with hcf
        cases hcf
        simp at hcB
      · have hu2 := at_unique 6 c p ⟨A, [s2, s2, s1], s0, []⟩ 2 hc at_six_init
        rcases hu2 with ⟨hcf, hpq2⟩
        cases hcf
        simp at hcB
      · have hu2 := at_unique 7 c p ⟨B, [s1, s2, s2, s1], s0, []⟩ 3 hc at_seven_init
        rcases hu2 with ⟨hcf, hpq2⟩
        cases hcf
        simp at hhead
      · have hu2 := at_unique 8 c p ⟨A, [s2, s2, s1], s1, [s2]⟩ 2 hc at_eight_init
        rcases hu2 with ⟨hcf, hpq2⟩
        cases hcf
        simp at hcB
      · have hu2 := at_unique 9 c p ⟨A, [s2, s1], s2, [s2, s2]⟩ 1 hc at_nine_init
        rcases hu2 with ⟨hcf, hpq2⟩
        cases hcf
        simp at hcB
      · have hu2 := at_unique 10 c p ⟨A, [s1], s2, [s1, s2, s2]⟩ 0 hc at_ten_init
        rcases hu2 with ⟨hcf, hpq2⟩
        cases hcf
        simp at hcB
      · have hbad := hpos 10 ⟨A, [s1], s2, [s1, s2, s2]⟩ 0 (by omega) hngt at_ten_init
        omega

/-! The full WC-110 target follows once the reachable target is known to sit
    at a positive cell; `last_crossing_safe` then supplies the crossing data. -/

theorem never_B_two_from_visits_of_pos (hBVD : Targets.BVisitDanger)
    (hEWZF : Targets.EntryWordsZeroFree) (hES : Targets.EntryShape)
    (hOAD : Targets.OrbitAvoidsDanger) :
    ∀ c, Reachable c → c.state = B → c.right = [] → c.head = s2 →
      (∃ n p, At n c p ∧ 1 ≤ p) → False := by
  intro c hreach hcB hright hhead ⟨n, p, hc, hp⟩
  rcases last_crossing_safe n c p hc hp with ⟨m, d, e, hm, hd, he, hpos⟩
  exact never_B_two_at_crossing hBVD hEWZF hES hOAD n c p m d e
    hc hcB hright hhead hp hm hd he hpos
end WilyCoyote.Solved
