import WilyCoyote.Proofs.CellsCommon
/-!
# WC-143 `SignalPeriodic`

Every cell's stream of signals is eventually periodic with a power-of-two period.

* Cell 0 always receives `arrive 0`; cell 0 always holds 1 (`cStep`), so cell 1 always
  receives `arrive 1`; cell 1 is swapped by `cStep` every tick, so cell 2 receives a
  stream of period 2.
* From cell 2 on, a cell's value before tick `n + 1` is `cellStep` of its value and the
  signal it receives (`val_succ`), and what it passes on is the second component, except
  when the next cell lies beyond the four padding blanks, where the signal is `none`
  (`signal_succ`). Words never shrink, so either the next cell is eventually always
  inside the padded word, or it is always outside and its signal is eventually `none`.
* In the first case, if the input has period `P` from time `t`, let `F` be the effect of
  one period on the cell's value. Values that are not 0 stay not 0 (`cellStep_ne`), and
  every map `f` on three symbols that keeps 1 and 2 away from 0 satisfies `f⁴ = f²`
  (`four_two`). So the value has period `2P` from `t + 2P`, and so has the output.

The argument does not assume the counter is safe: it holds whether or not a halt signal
ever appears. Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open WilyCoyote Sym Cells

namespace Periodic

/-- The value of cell `k` before tick `n`. -/
def val (k n : Nat) : Sym := (cellIter n).getD k s0

theorem padded_getD (w : List Sym) (k : Nat) : (padded w).getD k s0 = w.getD k s0 :=
  getD_append_rep w 4 k

theorem signal_succ (k n : Nat) :
    signal (k + 1) n =
      if k + 1 < (cellIter n).length + 4 then (cellStep (val k n) (signal k n)).2
      else .none := by
  show (runCells (.arrive 0) (padded (cellIter n))).2.getD (k + 1) .none = _
  rw [runCells_getD2, padded_getD]
  simp [padded, signal, val]

theorem val_succ (k n : Nat) (hk : 2 ≤ k) :
    val k (n + 1) = (cellStep (val k n) (signal k n)).1 := by
  obtain ⟨X, q, h1, _, _, h4, _⟩ := tick_facts (cellIter n) (cellIter_good n).1
  show (cellsTick (cellIter n)).getD k s0 = _
  rw [h4, cStep_getD X k hk, ← getD_append_rep X q k, ← h1, runCells_getD1, padded_getD]
  rfl

theorem signal_zero (n : Nat) : signal 0 n = .arrive 0 := by
  show (runCells (.arrive 0) (padded (cellIter n))).2.getD 0 .none = _
  obtain ⟨⟨_, hne⟩, _⟩ := cellIter_good n
  cases h : cellIter n with
  | nil => exact absurd h hne
  | cons y rest => rfl

/-- What `cStep` does to cells 0 and 1 of the new word. -/
theorem tick_low (n : Nat) :
    val 0 (n + 1) = s1 ∧
      val 1 (n + 1) = flipSym ((cellStep (val 1 n) (signal 1 n)).1) := by
  obtain ⟨X, q, h1, _, h3, h4, _⟩ := tick_facts (cellIter n) (cellIter_good n).1
  have hl := (cellIter_good n).2
  obtain ⟨x, b, r, rfl⟩ : ∃ x b r, X = x :: b :: r := by
    rcases X with _ | ⟨x, _ | ⟨b, r⟩⟩
    · simp only [List.length_nil] at h3; omega
    · simp only [List.length_cons, List.length_nil] at h3; omega
    · exact ⟨x, b, r, rfl⟩
  have e : b = (cellStep (val 1 n) (signal 1 n)).1 := by
    have := runCells_getD1 (padded (cellIter n)) (.arrive 0) 1
    rw [h1, padded_getD] at this
    exact this
  refine ⟨?_, ?_⟩
  · show (cellsTick (cellIter n)).getD 0 s0 = s1
    rw [h4]; rfl
  · show (cellsTick (cellIter n)).getD 1 s0 = _
    rw [h4, ← e]; rfl

theorem val_zero (n : Nat) : val 0 n = s1 := by
  cases n with
  | zero => rfl
  | succ n => exact (tick_low n).1

theorem signal_one (n : Nat) : signal 1 n = .arrive 1 := by
  rw [signal_succ 0 n, if_pos (by have := (cellIter_good n).2; omega), val_zero, signal_zero]
  rfl

theorem getD_nz : ∀ (l : List Sym) (k : Nat), (∀ z ∈ l, z ≠ s0) → k < l.length →
    l.getD k s0 ≠ s0
  | [], _, _, h => absurd h (by simp)
  | z :: _, 0, hz, _ => by simpa using hz z (by simp)
  | _ :: l, k + 1, hz, h => by
    simp only [gcs]
    exact getD_nz l k (fun y hy => hz y (by simp [hy])) (by simpa using h)

theorem val_one_succ (n : Nat) : val 1 (n + 1) = flipSym (val 1 n) := by
  rw [(tick_low n).2, signal_one]
  have hnz : val 1 n ≠ s0 :=
    getD_nz _ 1 (cellIter_good n).1.1 (by have := (cellIter_good n).2; omega)
  cases h : val 1 n
  · exact absurd h hnz
  all_goals rfl

theorem signal_two (n : Nat) : signal 2 (n + 2) = signal 2 n := by
  rw [signal_succ 1 (n + 2), signal_succ 1 n,
    if_pos (by have := (cellIter_good (n + 2)).2; omega),
    if_pos (by have := (cellIter_good n).2; omega), signal_one, signal_one,
    val_one_succ, val_one_succ]
  cases val 1 n <;> rfl

/-! ### One cell driven by an eventually periodic stream -/

/-- The value after `r` ticks, starting at tick `m` from value `x`. -/
def evo (s : Nat → Signal) : Nat → Nat → Sym → Sym
  | _, 0, x => x
  | m, r + 1, x => evo s (m + 1) r (cellStep x (s m)).1

theorem evo_val (s : Nat → Signal) (V : Nat → Sym)
    (hV : ∀ n, V (n + 1) = (cellStep (V n) (s n)).1) :
    ∀ r m, V (m + r) = evo s m r (V m)
  | 0, _ => rfl
  | r + 1, m => by
    show V (m + (r + 1)) = evo s (m + 1) r (cellStep (V m) (s m)).1
    rw [← hV, ← evo_val s V hV r (m + 1), Nat.add_right_comm, Nat.add_assoc]

theorem evo_shift (s : Nat → Signal) (P t : Nat) (hs : ∀ n, t ≤ n → s (n + P) = s n) :
    ∀ r m x, t ≤ m → evo s (m + P) r x = evo s m r x
  | 0, _, _, _ => rfl
  | r + 1, m, x, hm => by
    show evo s (m + P + 1) r (cellStep x (s (m + P))).1 = evo s (m + 1) r (cellStep x (s m)).1
    rw [hs m hm, show m + P + 1 = (m + 1) + P by omega]
    exact evo_shift s P t hs r (m + 1) _ (by omega)

theorem evo_shift_mul (s : Nat → Signal) (P t : Nat) (hs : ∀ n, t ≤ n → s (n + P) = s n)
    (r : Nat) (x : Sym) : ∀ i, evo s (t + i * P) r x = evo s t r x
  | 0 => by simp
  | i + 1 => by
    rw [show t + (i + 1) * P = (t + i * P) + P by rw [Nat.succ_mul]; omega,
      evo_shift s P t hs r _ x (by omega)]
    exact evo_shift_mul s P t hs r x i

theorem evo_ne (s : Nat → Signal) : ∀ r m x, x ≠ s0 → evo s m r x ≠ s0
  | 0, _, _, h => h
  | r + 1, m, x, h => evo_ne s r (m + 1) _ (cellStep_ne x (s m) h)

/-- A map on the three symbols that keeps 1 and 2 away from 0 satisfies `f⁴ = f²`. -/
theorem four_two (f : Sym → Sym) (hf : ∀ x, x ≠ s0 → f x ≠ s0) (x : Sym) :
    f (f (f (f x))) = f (f x) := by
  have h1 := hf s1 (by decide)
  have h2 := hf s2 (by decide)
  cases x <;> cases e0 : f s0 <;> cases e1 : f s1 <;> cases e2 : f s2 <;> simp_all

theorem val_periodic (s : Nat → Signal) (V : Nat → Sym)
    (hV : ∀ n, V (n + 1) = (cellStep (V n) (s n)).1) (P t : Nat)
    (hs : ∀ n, t ≤ n → s (n + P) = s n) :
    ∀ n, t + 2 * P ≤ n → V (n + 2 * P) = V n := by
  let F : Sym → Sym := evo s t P
  have hstep : ∀ i, V (t + (i + 1) * P) = F (V (t + i * P)) := by
    intro i
    rw [show t + (i + 1) * P = (t + i * P) + P by rw [Nat.succ_mul]; omega,
      evo_val s V hV P, evo_shift_mul s P t hs]
  have h4 : V (t + 4 * P) = V (t + 2 * P) := by
    have b1 : V (t + P) = F (V t) := by
      have := hstep 0; rwa [show t + (0 + 1) * P = t + P by omega,
        show t + 0 * P = t by omega] at this
    have b2 : V (t + 2 * P) = F (V (t + P)) := by
      have := hstep 1; rwa [show t + (1 + 1) * P = t + 2 * P by omega,
        show t + 1 * P = t + P by omega] at this
    have b3 : V (t + 3 * P) = F (V (t + 2 * P)) := by
      have := hstep 2; rwa [show t + (2 + 1) * P = t + 3 * P by omega] at this
    have b4 : V (t + 4 * P) = F (V (t + 3 * P)) := by
      have := hstep 3; rwa [show t + (3 + 1) * P = t + 4 * P by omega] at this
    rw [b4, b3, b2, b1]
    exact four_two F (fun x hx => evo_ne s P t x hx) (V t)
  have hs2 : ∀ n, t ≤ n → s (n + 2 * P) = s n := by
    intro n hn
    rw [show n + 2 * P = (n + P) + P by omega, hs (n + P) (by omega), hs n hn]
  have key : ∀ r, V (t + 2 * P + r + 2 * P) = V (t + 2 * P + r) := by
    intro r
    induction r with
    | zero => rw [Nat.add_zero, show t + 2 * P + 2 * P = t + 4 * P by omega]; exact h4
    | succ r ih =>
      rw [show t + 2 * P + (r + 1) + 2 * P = (t + 2 * P + r + 2 * P) + 1 by omega,
        show t + 2 * P + (r + 1) = (t + 2 * P + r) + 1 by omega, hV, hV, ih,
        show t + 2 * P + r + 2 * P = (t + 2 * P + r) + 2 * P by omega,
        hs2 _ (by omega)]
  intro n hn
  have := key (n - (t + 2 * P))
  rwa [show t + 2 * P + (n - (t + 2 * P)) = n by omega] at this

end Periodic

open Periodic in
theorem SignalPeriodic : Targets.SignalPeriodic := by
  intro k
  induction k with
  | zero => exact ⟨0, 0, fun n _ => by rw [signal_zero, signal_zero]⟩
  | succ k ih =>
    rcases k with _ | _ | k
    · exact ⟨0, 0, fun n _ => by rw [signal_one, signal_one]⟩
    · exact ⟨0, 1, fun n _ => signal_two n⟩
    · -- cell k + 2 ≥ 2 drives cell k + 3
      obtain ⟨t, j, hp⟩ := ih
      by_cases hin : ∃ n0, k + 3 < (cellIter n0).length + 4
      · obtain ⟨n0, hn0⟩ := hin
        have hV := fun n => val_succ (k + 2) n (by omega)
        have hper := val_periodic (fun n => signal (k + 2) n) (val (k + 2)) hV (2 ^ j) t
          (fun n hn => hp n hn)
        refine ⟨max n0 (t + 2 * 2 ^ j), j + 1, fun n hn => ?_⟩
        have hmn : n0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
        have htn : t + 2 * 2 ^ j ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
        have e : n + 2 ^ (j + 1) = n + 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
        show signal (k + 2 + 1) (n + 2 ^ (j + 1)) = signal (k + 2 + 1) n
        rw [e, signal_succ (k + 2) (n + 2 * 2 ^ j), signal_succ (k + 2) n,
          if_pos (by have := cellIter_mono (show n0 ≤ n + 2 * 2 ^ j by omega); omega),
          if_pos (by have := cellIter_mono hmn; omega),
          hper n htn,
          show n + 2 * 2 ^ j = (n + 2 ^ j) + 2 ^ j by omega,
          hp (n + 2 ^ j) (by omega), hp n (by omega)]
      · refine ⟨0, 0, fun n _ => ?_⟩
        have hout : ∀ m, signal (k + 3) m = .none := by
          intro m
          show signal (k + 2 + 1) m = _
          rw [signal_succ (k + 2) m, if_neg (fun h => hin ⟨m, h⟩)]
        rw [hout, hout]

end WilyCoyote.Solved
