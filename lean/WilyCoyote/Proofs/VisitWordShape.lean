import WilyCoyote.Targets
/-!
# WC-132 `VisitWordShape`

For any zero-free non-dangerous word starting with `s1`, `visitWord (s1 :: t)` starts
with `s2 :: b :: r` where `b ≠ s0`.

Because `dangerStep 0 s1 = 1` and `flipSym (scanMid 0 s1) = s2`, `visitWord [s1]` is
`[s2, s1, s1, s2, s2]`, and for `t = x :: t'` we have
`visitWord (s1 :: x :: t') = s2 :: visitAux 1 (x :: t')`. Inspecting `visitAux 1 (x :: t')`
directly shows that it is always nonempty with a nonzero head `b`, except when `t' = []`
and `dangerStep 1 x = 2`, which is ruled out by `¬ Dangerous (s1 :: t)`.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

theorem VisitWordShape : Targets.VisitWordShape := by
  intro t hne hnd
  cases t with
  | nil =>
    exact ⟨s1, [s1, s2, s2], rfl, by decide⟩
  | cons x t' =>
    have hx : x ≠ s0 := hne x (by simp)
    cases x with
    | s0 => exact absurd rfl hx
    | s1 =>
      cases t' with
      | nil =>
        exfalso
        exact hnd rfl
      | cons y t'' =>
        exact ⟨s1, visitAux 2 (y :: t''), rfl, by decide⟩
    | s2 =>
      cases t' with
      | nil =>
        exact ⟨s2, [s1, s1, s2, s2], rfl, by decide⟩
      | cons y t'' =>
        exact ⟨s2, visitAux 1 (y :: t''), rfl, by decide⟩

end WilyCoyote.Solved
