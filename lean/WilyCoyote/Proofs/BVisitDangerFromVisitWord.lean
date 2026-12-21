import WilyCoyote.Targets
/-!
# WC-130 `BVisitDangerFromVisitWord`

`VisitWordCorrect` implies `BVisitDanger`: if an isolated B-visit to a zero-free word
puts state `B` on `s2` with `right = []` at step `k` (having stayed on cells `≥ 1`),
then step `k + 1` moves right to `p + 1 ≥ 2` in state `C` reading `s0` and step `k + 2`
halts (`none`), contradicting `BVisit` returning to cell `0` whenever `¬ Dangerous`.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

private theorem runP_add (m n : Nat) (x : Config × Int) :
    runP (m + n) x = (runP m x).bind (runP n) := by
  induction m generalizing x with
  | zero => simp [runP]
  | succ m ih =>
    rw [Nat.add_right_comm, runP, runP]
    cases h : stepP x with
    | none => simp
    | some x' => simp [ih]

private theorem runP_none_mono {n m : Nat} (h : n ≤ m) (x : Config × Int)
    (hn : runP n x = none) : runP m x = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [runP_add, hn]
  rfl

theorem BVisitDangerFromVisitWord : Targets.BVisitDangerFromVisitWord := by
  intro hVisit x r hne k c p hk hstay hB hright hhead
  by_cases hdang : Dangerous (x :: r)
  · exact hdang
  · exfalso
    obtain ⟨m, cm, hm, _, _⟩ := hVisit (x :: r) hne hdang
    simp only [List.headD_cons, List.tail_cons] at hm
    have hp1 : 1 ≤ p := hstay k (Nat.le_refl k) c p hk
    have hstep1 : stepP (c, p) = some (⟨C, s2 :: c.left, s0, []⟩, p + 1) := by
      rcases c with ⟨q, l, y, r'⟩
      simp only at hB hright hhead
      subst hB hright hhead
      rfl
    have hhalt : runP (k + 2) (⟨B, [], x, r⟩, 1) = none := by
      rw [runP_add, hk, Option.bind_some, runP, hstep1, Option.bind_some, runP]
      rfl
    by_cases hmle : m ≤ k
    · have := hstay m hmle cm 0 hm
      omega
    · by_cases hmeq : m = k + 1
      · subst hmeq
        rw [runP_add, hk, Option.bind_some, runP, hstep1, Option.bind_some, runP] at hm
        injection hm with hpair
        have := (Prod.mk.inj hpair).2
        omega
      · have hge : k + 2 ≤ m := by omega
        have hnone := runP_none_mono hge (⟨B, [], x, r⟩, 1) hhalt
        rw [hnone] at hm
        cases hm

end WilyCoyote.Solved
