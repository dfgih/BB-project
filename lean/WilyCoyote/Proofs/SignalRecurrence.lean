import WilyCoyote.Proofs.SignalPeriodic
/-!
# WC-142 `SignalRecurrence`

From cell 3 on, unless the cell receives the halt, the signal a cell sends is the stream
map `cellOut` applied to the signals it receives.

* A cell from index 3 on starts blank (the first word is 1 2 2) and from cell 2 on its
  value follows `cellStep` (`val_succ`), so its value is `cellVal` of its incoming stream.
* If the next cell lies inside the padded word, `signal_succ` is exactly `cellOut`.
* Otherwise either the cell itself lies past the padding, and receives and sends `none`,
  or it is the last padding blank. The word's cells pass on only `none`, `arrive` and
  `died` (`lastOut_S`), so the fourth blank receives `none`, `make 1` or `halt`
  (`blank3`); without the halt it sends `none`, matching the dropped signal.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open WilyCoyote Sym Cells Periodic

namespace Recurrence

/-- The signal leaving the last cell of a chain. -/
def lastOut : Signal → List Sym → Signal
  | s, [] => s
  | s, v :: l => lastOut (cellStep v s).2 l

theorem sigAt : ∀ (l : List Sym) (s : Signal) (m : List Sym) (i : Nat),
    (runCells s (l ++ m)).2.getD (l.length + i) .none = (runCells (lastOut s l) m).2.getD i .none
  | [], _, _, i => by simp [lastOut]
  | v :: l, s, m, i => by
    rw [List.cons_append, runCells_cons, List.length_cons,
      show l.length + 1 + i = (l.length + i) + 1 by omega, gcs]
    exact sigAt l _ m i

/-- Signals a cell of a zero-free word can pass on. -/
def InS (s : Signal) : Prop := s = .none ∨ (∃ a, s = .arrive a) ∨ s = .died

theorem step_S (v : Sym) (s : Signal) (hv : v ≠ s0) (hs : InS s) : InS (cellStep v s).2 := by
  rcases hs with rfl | ⟨a, rfl⟩ | rfl
  · left; rfl
  · by_cases hd : dangerStep a v ≤ 2
    · rw [cellStep_live a hv _ rfl hd]; exact Or.inr (Or.inl ⟨_, rfl⟩)
    · rw [cellStep_dead a hv (by omega)]; exact Or.inr (Or.inr rfl)
  · left; cases v
    · exact absurd rfl hv
    all_goals rfl

theorem lastOut_S : ∀ (l : List Sym) (s : Signal), (∀ z ∈ l, z ≠ s0) → InS s →
    InS (lastOut s l)
  | [], _, _, hs => hs
  | v :: l, s, hz, hs =>
    lastOut_S l _ (fun z hzl => hz z (by simp [hzl])) (step_S v s (hz v (by simp)) hs)

theorem blank3 (e : Signal) (he : InS e) :
    (runCells e [s0, s0, s0, s0]).2.getD 3 .none = .none ∨
    (runCells e [s0, s0, s0, s0]).2.getD 3 .none = .make 1 ∨
    (runCells e [s0, s0, s0, s0]).2.getD 3 .none = .halt := by
  rcases he with rfl | ⟨a, rfl⟩ | rfl
  · left; rfl
  · rcases a with _ | _ | a
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  · left; rfl

theorem sig_beyond : ∀ (l : List Sym) (s : Signal) (i : Nat), l.length ≤ i →
    (runCells s l).2.getD i .none = .none
  | [], _, _, _ => rfl
  | _ :: l, s, 0, h => absurd h (by simp)
  | _ :: l, s, i + 1, h => by
    rw [runCells_cons, gcs]; exact sig_beyond l _ i (by simpa using h)

theorem sym_beyond : ∀ (l : List Sym) (i : Nat), l.length ≤ i → l.getD i s0 = s0
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (by simp)
  | _ :: l, i + 1, h => by rw [gcs]; exact sym_beyond l i (by simpa using h)

theorem cellVal_eq (k : Nat) (hk : 3 ≤ k) : ∀ n, cellVal (fun m => signal k m) n = val k n
  | 0 => (sym_beyond [s1, s2, s2] k (by simp; omega)).symm
  | n + 1 => by
    show (cellStep (cellVal (fun m => signal k m) n) (signal k n)).1 = _
    rw [cellVal_eq k hk n, val_succ k n (by omega)]

end Recurrence

open Recurrence in
theorem SignalRecurrence : Targets.SignalRecurrence := by
  intro k n hk hh
  show signal (k + 1) n = (cellStep (cellVal (fun m => signal k m) n) (signal k n)).2
  rw [cellVal_eq k hk n, signal_succ k n]
  by_cases hin : k + 1 < (cellIter n).length + 4
  · rw [if_pos hin]
  · rw [if_neg hin]
    obtain ⟨⟨hz, _⟩, _⟩ := cellIter_good n
    have hval : val k n = s0 := sym_beyond _ k (by omega)
    rw [hval]
    by_cases hlast : k = (cellIter n).length + 3
    · -- the last padding blank
      have hs : signal k n = (runCells (lastOut (.arrive 0) (cellIter n)) [s0, s0, s0, s0]).2.getD 3 .none := by
        show (runCells (.arrive 0) (padded (cellIter n))).2.getD k .none = _
        rw [hlast]; exact sigAt _ _ _ 3
      rcases blank3 _ (lastOut_S _ _ hz (Or.inr (Or.inl ⟨0, rfl⟩))) with h | h | h
      · rw [hs, h]; rfl
      · rw [hs, h]; rfl
      · exact absurd (hs.trans h) hh
    · -- past the padding: nothing arrives
      have hs : signal k n = .none := by
        show (runCells (.arrive 0) (padded (cellIter n))).2.getD k .none = _
        exact sig_beyond _ _ _ (by simp [padded]; omega)
      rw [hs]; rfl

end WilyCoyote.Solved
