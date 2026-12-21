import WilyCoyote.Proofs.SignalRecurrence
/-!
# WC-152 `EventsTransduce`

From cell 3 on, as long as no halt has arrived, the events of cell `k + 1` are the 3-state
transducer `transduce s0` applied to the events of cell `k`.

Proof. A cell that receives `none` does not change and sends `none`, so dropping the `none`s
loses nothing. Two small lemmas about feeding one more event to the transducer
(`transduce_append`, `tstate_append`), the identification of the transducer's state with the
cell's value (`tstate_events`: the state after the events of ticks `0 … n-1` is
`cellVal`), and `SignalRecurrence` (cell `k + 1`'s signal is `cellOut` of cell `k`'s while no
halt arrives) give the statement by induction on `n`.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym Targets

namespace EventsTr

/-- The transducer's state after the events `es`, started in `v`. -/
def tstate : Sym → List Signal → Sym
  | v, [] => v
  | v, e :: es => tstate (cellStep v e).1 es

theorem tstate_append (v : Sym) (es : List Signal) (e : Signal) :
    tstate v (es ++ [e]) = (cellStep (tstate v es) e).1 := by
  induction es generalizing v with
  | nil => rfl
  | cons a es ih => exact ih _

theorem transduce_append (v : Sym) (es : List Signal) (e : Signal) :
    transduce v (es ++ [e]) =
      transduce v es ++ (if (cellStep (tstate v es) e).2 = .none then []
        else [(cellStep (tstate v es) e).2]) := by
  induction es generalizing v with
  | nil =>
    by_cases hs : (cellStep v e).2 = .none <;> simp [transduce, tstate, hs]
  | cons a es ih =>
    simp only [List.cons_append, transduce, tstate]
    rw [ih, List.append_assoc]
    rfl

theorem events_succ (k n : Nat) :
    events k (n + 1) = events k n ++ (if signal k n = .none then [] else [signal k n]) := by
  unfold events
  rw [List.range_succ, List.map_append, List.filter_append]
  by_cases h : signal k n = .none <;> simp [h]

theorem tstate_events (k : Nat) :
    ∀ n, tstate s0 (events k n) = cellVal (fun m => signal k m) n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [events_succ]
    show _ = (cellStep (cellVal (fun m => signal k m) n) (signal k n)).1
    by_cases h : signal k n = .none
    · simp [h, ih, cellStep]
    · simp only [h, ite_false]
      rw [tstate_append, ih]

end EventsTr

theorem EventsTransduce : Targets.EventsTransduce := by
  intro k n hk
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hh
    have hn : signal k n ≠ .halt := hh n (Nat.lt_succ_self n)
    have ih' := ih (fun m hm => hh m (Nat.lt_succ_of_lt hm))
    have hrec := SignalRecurrence k n hk hn
    rw [EventsTr.events_succ (k + 1) n, EventsTr.events_succ k n, ih', hrec]
    have hv : cellVal (fun m => signal k m) n = EventsTr.tstate s0 (events k n) :=
      (EventsTr.tstate_events k n).symm
    simp only [cellOut, hv]
    by_cases h : signal k n = .none
    · simp [h, cellStep]
    · simp only [h, ite_false]
      rw [EventsTr.transduce_append]

end WilyCoyote.Solved
