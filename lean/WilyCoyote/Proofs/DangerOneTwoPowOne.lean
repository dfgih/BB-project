import WilyCoyote.Targets
import WilyCoyote.Lemmas
import WilyCoyote.Proofs.DangerousZero

/-! Danger of the 1, 2^j, 1 word family (the zero-free starts of the backward chain). -/

namespace WilyCoyote.Solved
open Sym St

private theorem foldl_one_twos : ∀ j : Nat,
    List.foldl dangerStep 1 (List.replicate j s2) = 1 := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
      simp [List.replicate_succ, ih, dangerStep]

theorem danger_one_two_pow_one : ∀ j : Nat,
    Dangerous (s1 :: List.replicate j s2 ++ [s1]) := by
  intro j
  unfold Dangerous dangerRun
  simp [List.foldl_append, List.foldl_cons, dangerStep, foldl_one_twos]
end WilyCoyote.Solved
