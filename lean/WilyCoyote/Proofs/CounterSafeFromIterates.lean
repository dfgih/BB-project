import WilyCoyote.Targets
import WilyCoyote.Proofs.BVisitDeterministic
import WilyCoyote.Proofs.CounterZeroFree
/-!
# WC-134 `CounterSafeFromIterates`

With `VisitWordCorrect`, `IteratesSafe` implies `CounterSafe`.

By induction on `Counter w`, every counter word equals `tickIter n` for some `n`:
the base word `[s1, s2, s2]` is `tickIter 0`, and at each tick step `CounterZeroFree`
and `IteratesSafe` let `VisitWordCorrect` compute the B-visit, which `BVisitDeterministic`
identifies with `visitWord (tickIter n)`.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

theorem CounterSafeFromIterates : Targets.CounterSafeFromIterates := by
  intro hVisit hIter
  have hmem : ∀ w, Counter w → ∃ n, w = tickIter n := by
    intro w hc
    induction hc with
    | start => exact ⟨0, rfl⟩
    | @tick w0 w' hc0 htick ih =>
      obtain ⟨n, rfl⟩ := ih
      obtain ⟨v, hbv, rfl⟩ := htick
      have hzf : ∀ y ∈ tickIter n, y ≠ s0 := CounterZeroFree (tickIter n) hc0
      have hbv' : BVisit (tickIter n) (visitWord (tickIter n)) :=
        hVisit (tickIter n) hzf (hIter n)
      have hv : v = visitWord (tickIter n) :=
        BVisitDeterministic (tickIter n) v (visitWord (tickIter n)) hbv hbv'
      exact ⟨n + 1, by simp [tickIter, tickWord, hv]⟩
  intro w hc
  obtain ⟨n, rfl⟩ := hmem w hc
  exact hIter n

end WilyCoyote.Solved
