import WilyCoyote.Proofs.CellsCommon
/-!
# WC-141 `CellsTickCorrect`

The cell-by-cell tick is the tick: on a word without 0s that is not dangerous,
`cellsTick w = tickWord w`.

Proof: `runWord` (in `CellsCommon.lean`) follows the chain of one-cell machines along the
word by induction, case-splitting on the danger automaton (`dangerStep a y` live in state
0/1/2, or dead). In every case the new cell values are exactly `visitAux 0 w` followed by
blank cells, and the trailing blanks are stripped (`strip_eq`) because `visitAux` writes no
0s. The empty word is a direct computation.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open WilyCoyote Sym Cells

theorem CellsTickCorrect : Targets.CellsTickCorrect := by
  intro w hz hnd
  cases w with
  | nil => rfl
  | cons y rest =>
    obtain ⟨X, _, _, _, _, h4, h5⟩ := tick_facts (y :: rest) ⟨hz, by simp⟩
    rw [h4, (h5 hnd).1]
    rfl

end WilyCoyote.Solved
