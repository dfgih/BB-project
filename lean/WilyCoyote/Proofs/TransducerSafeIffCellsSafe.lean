import WilyCoyote.Proofs.EventsTransduce
import WilyCoyote.Proofs.Cell3Stream
import WilyCoyote.Proofs.AstraBridge
import WilyCoyote.Proofs.SignalRecurrence
import WilyCoyote.Proofs.CellsCommon
/-!
# WC-154 `TransducerSafeIffCellsSafe`

Bridge: the transducer core (no iterate of the transducer on `(1 d 2 0)ⁿ` begins with
arrive 2) is the cell-by-cell core (no blank cell's first signal is arrive 2).

* The events of cell `3 + j` over ticks `0 … N-1` are `transduceIter j` of the events of
  cell 3, as long as no halt has arrived (`EventsTransduce`, iterated), and the events of
  cell 3 over `4n` ticks are `cell3Word n` (`Cell3Stream`).
* The head of a cell's events is its first signal other than `none`.
* `CellsSafe → TransducerSafe`: `CellsSafe` gives full propagation, hence no halt anywhere
  (Astra's `wcEquiv`, `noHaltOfRecurrence`); a head `arrive 2` would be a first signal
  `arrive 2`.
* `TransducerSafe → CellsSafe`: by strong induction on the cell. Below cell `k` all cells are
  safe, which gives no halts and arrive indices at most 2 up to cell `k` (a halt can only
  come from `arrive 2` or more on a blank cell, and a blank cell's first signal is not
  `arrive 2`). A first signal `arrive 2` at cell `k` then gives a transducer iterate whose
  head is `arrive 2`.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym Targets

namespace Bridge

/-! ### Events and first signals -/

theorem events_nil_iff (k : Nat) :
    ∀ N, events k N = [] ↔ ∀ m, m < N → signal k m = .none := by
  intro N
  induction N with
  | zero => exact ⟨fun _ m hm => absurd hm (Nat.not_lt_zero m), fun _ => rfl⟩
  | succ N ih =>
    rw [EventsTr.events_succ]
    by_cases hN : signal k N = .none
    · simp only [hN, ite_true, List.append_nil]
      rw [ih]
      constructor
      · intro h m hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
        · exact h m hm
        · exact hN
      · intro h m hm
        exact h m (Nat.lt_succ_of_lt hm)
    · simp only [hN, ite_false]
      constructor
      · intro h
        simp at h
      · intro h
        exact absurd (h N (Nat.lt_succ_self N)) hN

theorem events_head_of_first (k n N : Nat) (prior : ∀ m < n, signal k m = .none)
    (hn : n < N) (hit : signal k n ≠ .none) :
    (events k N).head? = some (signal k n) := by
  obtain ⟨d, rfl⟩ : ∃ d, N = n + 1 + d := ⟨N - (n + 1), by omega⟩
  induction d with
  | zero =>
    rw [Nat.add_zero, EventsTr.events_succ, (events_nil_iff k n).mpr prior]
    simp [hit]
  | succ d ih =>
    have ih' := ih (by omega)
    rw [show n + 1 + (d + 1) = (n + 1 + d) + 1 from rfl, EventsTr.events_succ]
    cases hl : events k (n + 1 + d) with
    | nil => rw [hl] at ih'; simp at ih'
    | cons a t =>
      rw [hl] at ih'
      simp only [List.cons_append, List.head?_cons] at ih' ⊢
      exact ih'

theorem first_of_events_head (k : Nat) (s : Signal) :
    ∀ N, (events k N).head? = some s →
      ∃ n, n < N ∧ (∀ m < n, signal k m = .none) ∧ signal k n = s := by
  intro N
  induction N with
  | zero => intro h; simp [events] at h
  | succ N ih =>
    intro h
    rw [EventsTr.events_succ] at h
    by_cases he : events k N = []
    · have hpr := (events_nil_iff k N).mp he
      rw [he] at h
      by_cases hN : signal k N = .none
      · simp [hN] at h
      · simp [hN] at h
        exact ⟨N, Nat.lt_succ_self N, hpr, h⟩
    · have h2 : (events k N ++ (if signal k N = .none then [] else [signal k N])).head? =
          (events k N).head? := by
        cases hl : events k N with
        | nil => exact absurd hl he
        | cons a t => simp
      rw [h2] at h
      obtain ⟨n, hn, pr, hs⟩ := ih h
      exact ⟨n, Nat.lt_succ_of_lt hn, pr, hs⟩

/-! ### The events of cell 3 -/

theorem cell3Word_succ (N : Nat) : cell3Word (N + 1) = cell3Word N ++ cell3Cycle := by
  unfold cell3Word
  rw [List.replicate_succ', List.flatten_append]
  simp

theorem events3 : ∀ N, events 3 (4 * N) = cell3Word N := by
  intro N
  induction N with
  | zero => rfl
  | succ N ih =>
    have h0 : signal 3 (4 * N) = .arrive 1 := by
      rw [Cell3Stream (4 * N), show 4 * N % 4 = 0 by omega]; rfl
    have h1 : signal 3 (4 * N + 1) = .died := by
      rw [Cell3Stream (4 * N + 1), show (4 * N + 1) % 4 = 1 by omega]; rfl
    have h2 : signal 3 (4 * N + 2) = .arrive 2 := by
      rw [Cell3Stream (4 * N + 2), show (4 * N + 2) % 4 = 2 by omega]; rfl
    have h3 : signal 3 (4 * N + 3) = .arrive 0 := by
      rw [Cell3Stream (4 * N + 3), show (4 * N + 3) % 4 = 3 by omega]; rfl
    rw [cell3Word_succ, ← ih, show 4 * (N + 1) = 4 * N + 1 + 1 + 1 + 1 by omega]
    rw [EventsTr.events_succ, EventsTr.events_succ, EventsTr.events_succ,
      EventsTr.events_succ, h0, h1, h2, h3]
    simp [cell3Cycle]

/-! ### Iterating the transducer -/

theorem transduceIter_succ (j : Nat) : ∀ w, transduceIter (j + 1) w = transduce s0 (transduceIter j w) := by
  induction j with
  | zero => intro w; rfl
  | succ j ih => intro w; rw [transduceIter, ih (transduce s0 w)]; rfl

theorem events_iter (N : Nat) :
    ∀ j, (∀ i, i < j → ∀ m, m < N → signal (3 + i) m ≠ .halt) →
      events (3 + j) N = transduceIter j (events 3 N) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    rw [transduceIter_succ, ← ih (fun i hi m hm => h i (Nat.lt_succ_of_lt hi) m hm)]
    exact EventsTransduce (3 + j) N (by omega) (fun m hm => h j (Nat.lt_succ_self j) m hm)

/-! ### Halts and arrive indices -/

theorem cellStep_halt (v : Sym) (e : Signal) (h : (cellStep v e).2 = .halt) :
    e = .halt ∨ (v = s0 ∧ ∃ a, e = .arrive a ∧ 2 ≤ a) := by
  cases e with
  | none => simp [cellStep] at h
  | halt => exact Or.inl rfl
  | died => cases v <;> simp [cellStep] at h
  | make j => rcases j with _ | _ | _ | _ | j <;> cases v <;> simp [cellStep] at h
  | arrive a =>
    right
    cases v with
    | s0 =>
      refine ⟨rfl, a, rfl, ?_⟩
      rcases a with _ | _ | a
      · simp [cellStep] at h
      · simp [cellStep] at h
      · omega
    | s1 =>
      exfalso
      rcases hd : dangerStep a s1 with _ | _ | _ | d <;> simp [cellStep, hd] at h
    | s2 =>
      exfalso
      rcases hd : dangerStep a s2 with _ | _ | _ | d <;> simp [cellStep, hd] at h

theorem cellStep_arrive_le (v : Sym) (e : Signal) (b : Nat) (h : (cellStep v e).2 = .arrive b) :
    b ≤ 2 := by
  cases e with
  | none => simp [cellStep] at h
  | halt => simp [cellStep] at h
  | died => cases v <;> simp [cellStep] at h
  | make j => rcases j with _ | _ | _ | _ | j <;> cases v <;> simp [cellStep] at h
  | arrive a =>
    cases v with
    | s0 => rcases a with _ | _ | a <;> simp [cellStep] at h
    | s1 =>
      rcases hd : dangerStep a s1 with _ | _ | _ | d <;> simp [cellStep, hd] at h <;> omega
    | s2 =>
      rcases hd : dangerStep a s2 with _ | _ | _ | d <;> simp [cellStep, hd] at h <;> omega

/-- A blank cell hit by its first signal (not `none`, not the halt, not `arrive 2`, and an
arrive index at most 2) stops being blank. -/
theorem blank_first (e : Signal) (hn : e ≠ .none) (hh : e ≠ .halt) (h2 : e ≠ .arrive 2)
    (hle : ∀ a, e = .arrive a → a ≤ 2) : (cellStep s0 e).1 ≠ s0 := by
  cases e with
  | none => exact absurd rfl hn
  | halt => exact absurd rfl hh
  | died => simp [cellStep]
  | make j => rcases j with _ | _ | _ | _ | j <;> simp [cellStep]
  | arrive a =>
    rcases a with _ | _ | _ | a
    · simp [cellStep]
    · simp [cellStep]
    · exact absurd rfl h2
    · have := hle (a + 3) rfl
      omega

theorem cellVal_ne_after (s : Nat → Signal) (m0 : Nat) (h : cellVal s (m0 + 1) ≠ s0) :
    ∀ d, cellVal s (m0 + 1 + d) ≠ s0 := by
  intro d
  induction d with
  | zero => exact h
  | succ d ih =>
    show (cellStep (cellVal s (m0 + 1 + d)) (s (m0 + 1 + d))).1 ≠ s0
    exact Cells.cellStep_ne _ _ ih

/-- Cell `k`'s signals contain no halt and no `arrive a` with `a > 2`. -/
def Good (k : Nat) : Prop :=
  (∀ m, signal k m ≠ .halt) ∧ (∀ m a, signal k m = .arrive a → a ≤ 2)

/-- Cell `k`'s first signal other than `none` is not `arrive 2`. -/
def SafeAt (k : Nat) : Prop :=
  ∀ n, (∀ m < n, signal k m = .none) → signal k n ≠ .arrive 2

theorem exists_first (k : Nat) : ∀ m, signal k m ≠ .none →
    ∃ m0, m0 ≤ m ∧ (∀ x < m0, signal k x = .none) ∧ signal k m0 ≠ .none := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro hm
    by_cases hall : ∀ x, x < m → signal k x = .none
    · exact ⟨m, Nat.le_refl m, hall, hm⟩
    · have hex : ∃ x, x < m ∧ signal k x ≠ .none := by
        simp only [Classical.not_forall] at hall
        obtain ⟨x, hx, hne⟩ := hall
        exact ⟨x, hx, hne⟩
      obtain ⟨x, hx, hne⟩ := hex
      obtain ⟨m0, hle, hpr, hm0⟩ := ih x hx hne
      exact ⟨m0, Nat.le_trans hle (Nat.le_of_lt hx), hpr, hm0⟩

theorem good3 : Good 3 := by
  have key : ∀ m, signal 3 m = .arrive 1 ∨ signal 3 m = .died ∨ signal 3 m = .arrive 2 ∨
      signal 3 m = .arrive 0 := by
    intro m
    rw [Cell3Stream m]
    rcases (show m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 by omega) with h | h | h | h <;>
      rw [h] <;> simp [cell3Cycle]
  constructor
  · intro m hm
    rcases key m with h | h | h | h <;> rw [h] at hm <;> cases hm
  · intro m a hm
    rcases key m with h | h | h | h <;> rw [h] at hm <;> cases hm <;> omega

theorem good_succ (k : Nat) (hk : 3 ≤ k) (hg : Good k) (hs : SafeAt k) : Good (k + 1) := by
  have hrec : ∀ m, signal (k + 1) m = cellOut (fun m => signal k m) m :=
    fun m => SignalRecurrence k m hk (hg.1 m)
  constructor
  · intro m hm
    rw [hrec m] at hm
    unfold cellOut at hm
    rcases cellStep_halt _ _ hm with h | ⟨hv, a, he, ha⟩
    · exact hg.1 m h
    · have he' : signal k m = .arrive 2 := by
        have := hg.2 m a he
        have a2 : a = 2 := by omega
        rw [← a2]; exact he
      obtain ⟨m0, hle, hpr, hm0⟩ := exists_first k m (by rw [he']; intro h; cases h)
      by_cases hmm : m0 = m
      · rw [hmm] at hpr
        exact hs m hpr he'
      · have hlt : m0 < m := by omega
        have hblank : cellVal (fun m => signal k m) m0 = s0 :=
          Review.blankBefore _ _ hpr
        have h1 : cellVal (fun m => signal k m) (m0 + 1) ≠ s0 := by
          show (cellStep (cellVal (fun m => signal k m) m0) (signal k m0)).1 ≠ s0
          rw [hblank]
          exact blank_first _ hm0 (hg.1 _) (hs _ hpr) (fun a => hg.2 _ a)
        obtain ⟨d, hd⟩ : ∃ d, m = m0 + 1 + d := ⟨m - (m0 + 1), by omega⟩
        rw [hd] at hv
        exact cellVal_ne_after _ _ h1 d hv
  · intro m a hm
    rw [hrec m] at hm
    unfold cellOut at hm
    exact cellStep_arrive_le _ _ _ hm

theorem good_all (k : Nat) (hk : 3 ≤ k) (hs : ∀ k', 3 ≤ k' → k' < k → SafeAt k') : Good k := by
  obtain ⟨i, rfl⟩ : ∃ i, k = 3 + i := ⟨k - 3, by omega⟩
  induction i with
  | zero => exact good3
  | succ i ih =>
    exact good_succ (3 + i) (by omega) (ih (by omega) (fun k' h1 h2 => hs k' h1 (by omega)))
      (hs (3 + i) (by omega) (by omega))

/-! ### The two directions -/

theorem toTransducer (cs : CellsSafe) : TransducerSafe := by
  have law : Review.FullPropagation := Review.wcEquiv.mpr cs
  intro j n h
  have hev : events (3 + j) (4 * n) = transduceIter j (cell3Word n) := by
    rw [events_iter (4 * n) j
      (fun i _ m _ => Review.noHaltOfRecurrence law (3 + i) m (by omega)), events3]
  rw [← hev] at h
  obtain ⟨m, _, pr, hs⟩ := first_of_events_head (3 + j) _ _ h
  exact cs (3 + j) m (by omega) pr hs

theorem toCells (ts : TransducerSafe) : CellsSafe := by
  have main : ∀ k, 3 ≤ k → SafeAt k := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
      intro hk n prior bad
      have hgood : ∀ k', 3 ≤ k' → k' ≤ k → Good k' := fun k' h1 h2 =>
        good_all k' h1 (fun k'' h3 h4 => ih k'' (by omega) h3)
      obtain ⟨j, rfl⟩ : ∃ j, k = 3 + j := ⟨k - 3, by omega⟩
      have hh : (events (3 + j) (4 * (n + 1))).head? = some (.arrive 2) := by
        have := events_head_of_first (3 + j) n (4 * (n + 1)) prior (by omega)
          (by rw [bad]; intro h; cases h)
        rwa [bad] at this
      have hit : events (3 + j) (4 * (n + 1)) = transduceIter j (cell3Word (n + 1)) := by
        rw [events_iter (4 * (n + 1)) j
          (fun i hi m _ => (hgood (3 + i) (by omega) (by omega)).1 m), events3]
      rw [hit] at hh
      exact ts j (n + 1) hh
  intro k n hk
  exact main k hk n

end Bridge

theorem TransducerSafeIffCellsSafe : Targets.TransducerSafeIffCellsSafe :=
  ⟨Bridge.toCells, Bridge.toTransducer⟩

end WilyCoyote.Solved
