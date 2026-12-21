import WilyCoyote.Targets
import WilyCoyote.Basic
/-!
# WC-136 `AWalkRight`

Walking right in state A: from state A reading a 0 with `(2 1)ᵏ` to its right, the
machine crosses the block in exactly `4k` steps, leaving `(1 2)ᵏ` behind it (written
nearest first as `twoOne k`) and ending in state A reading a 0 again.

One 4-step cycle on `0 | 2 1`:
`A0 → 1RB`, `B2 → 2RC`, `C1 → 0LC`, `C2 → 2RA`, which turns `0 2 1` into `1 2 0`
with the head back in state A on the new 0. The cycle is checked by `rfl`; the
general case is induction on `k`, peeling one cycle off the front with `run_add`
and re-associating the pushed `(2 1)` block onto the left.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

/-- One 4-step cycle of the A-walk: the case `k = 1` of `AWalkRight`. -/
theorem aWalk_one_cycle (l r : List Sym) :
    run coyote 4 ⟨A, l, s0, s2 :: s1 :: r⟩ = some ⟨A, s2 :: s1 :: l, s0, r⟩ := rfl

/-- Appending one `(2 1)` block to the end of `(2 1)ⁿ` gives `(2 1)ⁿ⁺¹`. -/
theorem aWalk_twoOne_snoc (n : Nat) : twoOne n ++ [s2, s1] = twoOne (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show s2 :: s1 :: (twoOne n ++ [s2, s1]) = s2 :: s1 :: twoOne (n + 1)
    rw [ih]

theorem AWalkRight : Targets.AWalkRight := by
  intro k
  induction k with
  | zero =>
    intro l r
    simp [run, twoOne]
  | succ k ih =>
    intro l r
    have hN : 4 * (k + 1) = 4 + 4 * k := by omega
    have hfinal : twoOne k ++ (s2 :: s1 :: l) = twoOne (k + 1) ++ l := by
      rw [show (s2 :: s1 :: l) = [s2, s1] ++ l from rfl, ← List.append_assoc,
        aWalk_twoOne_snoc]
    calc
      run coyote (4 * (k + 1)) ⟨A, l, s0, twoOne (k + 1) ++ r⟩
        = (run coyote 4 ⟨A, l, s0, s2 :: s1 :: (twoOne k ++ r)⟩).bind
            (run coyote (4 * k)) := by rw [hN, run_add]; rfl
      _ = run coyote (4 * k) ⟨A, s2 :: s1 :: l, s0, twoOne k ++ r⟩ := by
            rw [aWalk_one_cycle]; rfl
      _ = some ⟨A, twoOne k ++ (s2 :: s1 :: l), s0, r⟩ := ih (s2 :: s1 :: l) r
      _ = some ⟨A, twoOne (k + 1) ++ l, s0, r⟩ := by rw [hfinal]

end WilyCoyote.Solved
