import DLBAParity.Targets
import DLBAProofs.HwDecS6Top
import DLBAProofs.EvenBB
import DLBAProofs.SweepLadder

/-!
# Work0 deciders give halting deciders

From a machine `M` (`q` states) that halts on every input with the answer in the first
work cell, build `wrap M` (`q + 2` states): it runs `M`; wherever `M` would halt it instead
walks to the left end marker (state `W = q`), steps onto cell 1 (state `C = q + 1`), halts if
that cell holds `1` and otherwise loops forever between `C` and `W`.

Consequences: `Work0DecidesPair f → HaltDecidesPair f`, `Work0Decides f → HaltDecides f`,
DP-038 → DP-033 and DP-037 → DP-032.
-/

namespace DLBAParity
namespace HwDecW0H

/-- Entries that do not halt by themselves: right kind of symbol written, not moving off
the tape at an end marker. -/
def okEntry : Cell → Cell → Dir → Bool
  | .lend, .lend, .R => true
  | .rend, .rend, .L => true
  | .work _, .work _, _ => true
  | _, _, _ => false

def stW (q : Nat) : Fin (q + 2) := ⟨q, by omega⟩
def stC (q : Nat) : Fin (q + 2) := ⟨q + 1, by omega⟩
def up {q : Nat} (s : Fin q) : Fin (q + 2) := ⟨s.val, by omega⟩

/-- The walk-left state `W`: keep the cell, move left; on the left end marker go to `C`. -/
def walkδ (q : Nat) : Cell → Option (Fin (q + 2) × Cell × Dir)
  | .lend => some (stC q, .lend, .R)
  | .work a => some (stW q, .work a, .L)
  | .rend => some (stW q, .rend, .L)

/-- The check state `C`: halt on `1`, go back to `W` on `0`. -/
def checkδ (q : Nat) : Cell → Option (Fin (q + 2) × Cell × Dir)
  | .work a => if a = 0 then some (stW q, .work 0, .L) else none
  | _ => none

def wrap {q : Nat} (M : Machine q) : Machine (q + 2) where
  δ s c :=
    if hs : s.val < q then
      match M.δ ⟨s.val, hs⟩ c with
      | none => walkδ q c
      | some (s', w, d) => if okEntry c w d then some (up s', w, d) else walkδ q c
    else if s.val = q then walkδ q c
    else checkδ q c

def lift {q : Nat} (c : Config q) : Config (q + 2) := ⟨up c.state, c.head, c.tape⟩

theorem wrap_up {q : Nat} (M : Machine q) (s : Fin q) (x : Cell) :
    (wrap M).δ (up s) x =
      match M.δ s x with
      | none => walkδ q x
      | some (s', w, d) => if okEntry x w d then some (up s', w, d) else walkδ q x := by
  simp [wrap, up]

theorem wrap_W {q : Nat} (M : Machine q) (x : Cell) : (wrap M).δ (stW q) x = walkδ q x := by
  simp [wrap, stW]

theorem wrap_C {q : Nat} (M : Machine q) (x : Cell) : (wrap M).δ (stC q) x = checkδ q x := by
  have h1 : ¬ (q + 1 < q) := by omega
  have h2 : ¬ (q + 1 = q) := by omega
  simp [wrap, stC, h1, h2]

theorem read_cases {q : Nat} (c : Config q) : (c.head = 0 ∧ read c = .lend) ∨
    (∃ a, c.head ≠ 0 ∧ c.head ≤ c.tape.length ∧ c.tape[c.head - 1]? = some a ∧ read c = .work a) ∨
    (c.head ≠ 0 ∧ c.tape.length < c.head ∧ read c = .rend) := by
  unfold read
  by_cases h0 : c.head = 0
  · simp [h0]
  · cases hx : c.tape[c.head - 1]? with
    | some a =>
      have := (List.getElem?_eq_some_iff.mp hx).1
      right; left; refine ⟨a, h0, by omega, rfl, ?_⟩; simp [h0]
    | none =>
      have := List.getElem?_eq_none_iff.mp hx
      right; right; refine ⟨h0, by omega, ?_⟩; simp [h0]

theorem read_lend {q : Nat} (c : Config q) (h : read c = .lend) : c.head = 0 := by
  rcases read_cases c with ⟨h0, _⟩ | ⟨a, _, _, _, hr⟩ | ⟨_, _, hr⟩
  · exact h0
  · rw [hr] at h; cases h
  · rw [hr] at h; cases h

theorem read_work {q : Nat} (c : Config q) (a : Fin 2) (h : read c = .work a) :
    c.head ≠ 0 ∧ c.tape[c.head - 1]? = some a ∧ c.head ≤ c.tape.length := by
  rcases read_cases c with ⟨_, hr⟩ | ⟨b, h0, hl, hb, hr⟩ | ⟨_, _, hr⟩
  · rw [hr] at h; cases h
  · rw [hr] at h; cases h; exact ⟨h0, hb, hl⟩
  · rw [hr] at h; cases h

theorem read_rend {q : Nat} (c : Config q) (h : read c = .rend) :
    c.head ≠ 0 ∧ c.tape.length < c.head := by
  rcases read_cases c with ⟨_, hr⟩ | ⟨b, _, _, _, hr⟩ | ⟨h0, h1, _⟩
  · rw [hr] at h; cases h
  · rw [hr] at h; cases h
  · exact ⟨h0, h1⟩

theorem list_set_eq_self {α : Type} (l : List α) (i : Nat) (x : α)
    (h : l[i]? = some x) : l.set i x = l := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero => simp at h; subst h; rfl
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      simp [List.set, ih j h]

/-- Where the wrapped machine goes when `M` halts. -/
def gad {q : Nat} (c : Config q) : Config (q + 2) :=
  match read c with
  | .lend => ⟨stC q, 1, c.tape⟩
  | _ => ⟨stW q, c.head - 1, c.tape⟩

theorem step_some {q : Nat} (M : Machine q) (c c1 : Config q) (h : step M c = some c1) :
    step (wrap M) (lift c) = some (lift c1) := by
  unfold step at h ⊢
  have hr : read (lift c) = read c := rfl
  rw [hr]
  have hs : (lift c).state = up c.state := rfl
  rw [hs, wrap_up]
  cases hM : M.δ c.state (read c) with
  | none => simp [hM] at h
  | some e =>
    obtain ⟨s', w, d⟩ := e
    simp only [hM] at h ⊢
    cases hrc : read c with
    | lend =>
      have h0 := read_lend c hrc
      cases w <;> cases d <;> simp [okEntry, lift, h0, hrc] at h ⊢ <;> (try (subst h; simp)) <;> (try (obtain ⟨h1, h2⟩ := h; subst h2; simp [h1])) <;> (try (obtain ⟨h1, h2⟩ := h; exfalso; omega)) <;> (try (exfalso; omega))
    | rend =>
      have h0 := read_rend c hrc
      cases w <;> cases d <;> simp [okEntry, lift, h0.1, hrc] at h ⊢ <;> (try (subst h; simp)) <;> (try (obtain ⟨h1, h2⟩ := h; subst h2; simp [h1])) <;> (try (obtain ⟨h1, h2⟩ := h; exfalso; omega)) <;> (try (exfalso; omega))
    | work a =>
      have h0 := read_work c a hrc
      cases w <;> cases d <;> simp [okEntry, lift, h0.1, hrc] at h ⊢ <;> (try (subst h; simp)) <;> (try (obtain ⟨h1, h2⟩ := h; subst h2; simp [h1])) <;> (try (obtain ⟨h1, h2⟩ := h; exfalso; omega)) <;> (try (exfalso; omega))

theorem step_none {q : Nat} (M : Machine q) (c : Config q) (h : step M c = none) :
    step (wrap M) (lift c) = some (gad c) := by
  have hδ : (wrap M).δ (lift c).state (read (lift c)) = walkδ q (read c) := by
    show (wrap M).δ (up c.state) (read c) = _
    rw [wrap_up]
    cases hM : M.δ c.state (read c) with
    | none => rfl
    | some e =>
      obtain ⟨s', w, d⟩ := e
      simp only
      unfold step at h
      rw [hM] at h
      cases hrc : read c with
      | lend =>
        have h0 := read_lend c hrc
        cases w <;> cases d <;> simp [okEntry, h0, hrc] at h ⊢
      | rend =>
        have h0 := read_rend c hrc
        cases w <;> cases d <;> simp [okEntry, h0.1, hrc] at h ⊢ <;> (try (exfalso; omega))
      | work a =>
        have h0 := read_work c a hrc
        cases w <;> cases d <;> simp [okEntry, h0.1, hrc] at h ⊢ <;> (try (exfalso; omega))
  unfold step
  rw [hδ]
  have hr : read (lift c) = read c := rfl
  rw [hr]
  unfold gad
  cases hrc : read c with
  | lend =>
    have h0 := read_lend c hrc
    simp [walkδ, lift, h0]
  | rend =>
    have h0 := read_rend c hrc
    simp [walkδ, lift, h0]
  | work a =>
    have h0 := read_work c a hrc
    simp [walkδ, lift, h0.1, list_set_eq_self _ _ _ h0.2.1]

theorem run_add {q : Nat} (M : Machine q) (a b : Nat) (c : Config q) :
    run M (a + b) c = (run M a c).bind (run M b) := by
  induction a generalizing c with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add]
    show (step M c).bind (run M (a + b)) = ((step M c).bind (run M a)).bind (run M b)
    cases step M c with
    | none => rfl
    | some c1 => exact ih c1

theorem run_lift {q : Nat} (M : Machine q) (t : Nat) (c c' : Config q)
    (h : run M t c = some c') : run (wrap M) t (lift c) = some (lift c') := by
  induction t generalizing c with
  | zero => simp [run] at h ⊢; rw [h]
  | succ t ih =>
    show (step (wrap M) (lift c)).bind (run (wrap M) t) = _
    have h' : (step M c).bind (run M t) = some c' := h
    cases hs : step M c with
    | none => rw [hs] at h'; simp at h'
    | some c1 =>
      rw [hs] at h'
      rw [step_some M c c1 hs]
      exact ih c1 h'

theorem walk {q : Nat} (M : Machine q) (tape : List (Fin 2)) (p : Nat) :
    run (wrap M) p ⟨stW q, p, tape⟩ = some ⟨stW q, 0, tape⟩ := by
  induction p with
  | zero => rfl
  | succ p ih =>
    show (step (wrap M) ⟨stW q, p + 1, tape⟩).bind (run (wrap M) p) = _
    have hst : step (wrap M) ⟨stW q, p + 1, tape⟩ = some ⟨stW q, p, tape⟩ := by
      unfold step
      rw [wrap_W]
      cases hrc : read (⟨stW q, p + 1, tape⟩ : Config (q + 2)) with
      | lend =>
        have := read_lend _ hrc
        simp at this
      | rend =>
        simp [walkδ]
      | work a =>
        have h0 := read_work _ a hrc
        simp at h0
        simp [walkδ, list_set_eq_self _ _ _ h0.1]
    rw [hst]
    exact ih

theorem W0_to_C {q : Nat} (M : Machine q) (tape : List (Fin 2)) :
    step (wrap M) ⟨stW q, 0, tape⟩ = some ⟨stC q, 1, tape⟩ := by
  unfold step
  simp [wrap_W, read, walkδ]

/-- After `M` halts, the wrapped machine reaches state `C` on cell 1. -/
theorem reach_C {q : Nat} (M : Machine q) (c : Config q) (h : step M c = none) :
    ∃ u, run (wrap M) u (lift c) = some ⟨stC q, 1, c.tape⟩ := by
  cases hrc : read c with
  | lend =>
    refine ⟨1, ?_⟩
    show (step (wrap M) (lift c)).bind (run (wrap M) 0) = _
    rw [step_none M c h]
    simp [gad, hrc, run]
  | rend =>
    refine ⟨1 + ((c.head - 1) + 1), ?_⟩
    rw [run_add]
    have h1 : run (wrap M) 1 (lift c) = some ⟨stW q, c.head - 1, c.tape⟩ := by
      show (step (wrap M) (lift c)).bind (run (wrap M) 0) = _
      rw [step_none M c h]
      simp [gad, hrc, run]
    rw [h1]
    simp only [Option.bind_some]
    rw [run_add, walk]
    simp only [Option.bind_some]
    show (step (wrap M) _).bind (run (wrap M) 0) = _
    rw [W0_to_C]; rfl
  | work a =>
    refine ⟨1 + ((c.head - 1) + 1), ?_⟩
    rw [run_add]
    have h1 : run (wrap M) 1 (lift c) = some ⟨stW q, c.head - 1, c.tape⟩ := by
      show (step (wrap M) (lift c)).bind (run (wrap M) 0) = _
      rw [step_none M c h]
      simp [gad, hrc, run]
    rw [h1]
    simp only [Option.bind_some]
    rw [run_add, walk]
    simp only [Option.bind_some]
    show (step (wrap M) _).bind (run (wrap M) 0) = _
    rw [W0_to_C]; rfl

theorem C_one {q : Nat} (M : Machine q) (tape : List (Fin 2)) (h : tape[0]? = some 1) :
    step (wrap M) ⟨stC q, 1, tape⟩ = none := by
  unfold step
  have hr : read (⟨stC q, 1, tape⟩ : Config (q + 2)) = .work 1 := by simp [read, h]
  rw [hr, wrap_C]
  simp [checkδ]

theorem C_zero {q : Nat} (M : Machine q) (tape : List (Fin 2)) (h : tape[0]? = some 0) :
    step (wrap M) ⟨stC q, 1, tape⟩ = some ⟨stW q, 0, tape⟩ := by
  unfold step
  have hr : read (⟨stC q, 1, tape⟩ : Config (q + 2)) = .work 0 := by simp [read, h]
  rw [hr, wrap_C]
  simp [checkδ, list_set_eq_self _ _ _ h]

/-- Halted runs cannot be extended. -/
theorem run_after_halt {q : Nat} (M : Machine q) (c d : Config q) (t u : Nat)
    (h1 : run M t c = some d) (h2 : step M d = none) : run M (t + (u + 1)) c = none := by
  rw [run_add, h1]
  show (step M d).bind (run M u) = none
  rw [h2]; rfl

theorem loop_forever {q : Nat} (M : Machine q) (tape : List (Fin 2)) (h : tape[0]? = some 0) :
    ∀ t, ∃ y, run (wrap M) t ⟨stC q, 1, tape⟩ = some y ∧ step (wrap M) y ≠ none := by
  have key : ∀ t, (run (wrap M) t ⟨stC q, 1, tape⟩ = some ⟨stC q, 1, tape⟩ ∨
      run (wrap M) t ⟨stC q, 1, tape⟩ = some ⟨stW q, 0, tape⟩) := by
    intro t
    induction t with
    | zero => left; rfl
    | succ t ih =>
      rw [show t + 1 = t + 1 from rfl, run_add]
      rcases ih with ih | ih
      · rw [ih]; right
        show (step (wrap M) _).bind (run (wrap M) 0) = _
        rw [C_zero M tape h]; rfl
      · rw [ih]; left
        show (step (wrap M) _).bind (run (wrap M) 0) = _
        rw [W0_to_C]; rfl
  intro t
  rcases key t with k | k
  · exact ⟨_, k, by rw [C_zero M tape h]; simp⟩
  · exact ⟨_, k, by rw [W0_to_C]; simp⟩

theorem not_halts_of_loop {q : Nat} (M : Machine q) (c x : Config q) (T : Nat)
    (hT : run M T c = some x)
    (hx : ∀ t, ∃ y, run M t x = some y ∧ step M y ≠ none) : ¬ Halts M c := by
  rintro ⟨t, d, hd, hs⟩
  by_cases hle : T ≤ t
  · obtain ⟨y, hy, hy'⟩ := hx (t - T)
    have : run M t c = some y := by
      rw [show t = T + (t - T) by omega, run_add, hT]; exact hy
    rw [hd] at this
    cases this
    exact hy' hs
  · have := run_after_halt M c d t (T - t - 1) hd hs
    rw [show t + (T - t - 1 + 1) = T by omega, hT] at this
    cases this

theorem halts_of_one {q : Nat} (M : Machine q) (c : Config q) (h : HaltsWithWork0 M c 1) :
    Halts (wrap M) (lift c) := by
  obtain ⟨t, c', hr, hs, h0⟩ := h
  obtain ⟨u, hu⟩ := reach_C M c' hs
  refine ⟨t + u, ⟨stC q, 1, c'.tape⟩, ?_, C_one M c'.tape h0⟩
  rw [run_add, run_lift M t c c' hr]
  exact hu

theorem not_halts_of_zero {q : Nat} (M : Machine q) (c : Config q) (h : HaltsWithWork0 M c 0) :
    ¬ Halts (wrap M) (lift c) := by
  obtain ⟨t, c', hr, hs, h0⟩ := h
  obtain ⟨u, hu⟩ := reach_C M c' hs
  apply not_halts_of_loop (wrap M) (lift c) ⟨stC q, 1, c'.tape⟩ (t + u)
  · rw [run_add, run_lift M t c c' hr]; exact hu
  · exact loop_forever M c'.tape h0

/-- The core: a machine with a Work0 answer gives a machine halting exactly on `1`. -/
theorem halts_iff {q : Nat} (M : Machine q) (c : Config q) (P : Prop)
    (h1 : P → HaltsWithWork0 M c 1) (h0 : ¬ P → HaltsWithWork0 M c 0) :
    Halts (wrap M) (lift c) ↔ P := by
  constructor
  · intro hh
    exact Classical.byContradiction fun hp => not_halts_of_zero M c (h0 hp) hh
  · intro hp
    exact halts_of_one M c (h1 hp)

theorem work0Pair_to_haltPair (f : Nat → Nat → Prop) :
    Work0DecidesPair f → HaltDecidesPair f := by
  rintro ⟨q, h, M, hM⟩
  refine ⟨q + 2, by omega, wrap M, ?_⟩
  intro n k hn
  exact halts_iff M (pairUnaryInput q h n k) (f n k) (hM n k hn).1 (hM n k hn).2

theorem work0_to_halt (f : Nat → Prop) : Work0Decides f → HaltDecides f := by
  rintro ⟨q, h, M, hM⟩
  refine ⟨q + 2, by omega, wrap M, ?_⟩
  intro n hn
  exact halts_iff M (unaryInput q h n) (f n) (hM n hn).1 (hM n hn).2

/-- DP-038 ⇒ DP-033. -/
theorem unary_of_work0 :
    Targets.HaltsWithinWork0DeciderUnary → Targets.HaltsWithinDeciderUnary :=
  work0Pair_to_haltPair HaltsWithin

/-- DP-037 ⇒ DP-032. -/
theorem binary_of_work0 :
    Targets.HaltsWithinWork0DeciderBinary → Targets.HaltsWithinDeciderBinary := by
  rintro ⟨q, h, M, hM⟩
  refine ⟨q + 2, by omega, wrap M, ?_⟩
  intro n R hn
  exact halts_iff M (pairBinaryInput q h n R) (HaltsWithin n R) (hM n R hn).1 (hM n R hn).2

/-- DP-034 ⇒ DP-012 and DP-035 ⇒ DP-013 (both already proved upstream; a check). -/
theorem parity_of_work0 : Targets.ParityWork0Decider → Targets.ParityDecider :=
  work0_to_halt BBOdd

end HwDecW0H
end DLBAParity

/-!
# S6U close: DP-038 and DP-033 from `HaltBound` (DP-001) and `BBExists` (DP-002), both proved upstream.
The lower bound for n ≥ 7 comes from `odd_lower` (odd n) and `hw_even` (T6, even n ≥ 8).
-/

namespace DLBAParity.HwDec6.Close
open DLBAParity

/-- The odd closed form (n² + 1)·2ⁿ + n − 2. -/
def oddVal (n : Nat) : Nat := (n * n + 1) * 2 ^ n + n - 2
/-- The even closed form (n² + n − 4)·2ⁿ + 2n + 3 (upstream `T6.t6`). -/
def evenVal (n : Nat) : Nat := (n * n + n - 4) * 2 ^ n + 2 * n + 3

theorem hw_iff {n v : Nat} (hv : IsBB n v) (R : Nat) : HaltsWithin n R ↔ v ≤ R := by
  obtain ⟨h, ⟨M, hM⟩, hle⟩ := hv
  constructor
  · intro hw; exact hw h M v hM
  · intro hvR h' M t ht; exact Nat.le_trans (hle M t ht) hvR

/-- Even `n ≥ 8`: `HaltsWithin n R ↔ evenVal n ≤ R` (upstream `T6.t6` with `T6.t4_holds`). -/
theorem hw_even (n R : Nat) (hn : 8 ≤ n) (hev : n % 2 = 0) :
    HaltsWithin n R ↔ evenVal n ≤ R :=
  hw_iff (T6.t6 T6.t4_holds n hn hev) R

/-- Lower bound for odd `n = 2k + 1` (upstream `oddLadder`, `SweepLadder`). -/
theorem odd_lower (k : Nat) (hk : 1 ≤ k) :
    HaltsAt (Solved.oddLadder k) (bbStart (2 * k + 1) (by omega)) (oddVal (2 * k + 1)) := by
  have := Solved.oddLadder_halts k hk
  have e : ((2 * k) * ((2 * k + 1) + 1) + 2) = (2 * k + 1) * (2 * k + 1) + 1 := by
    grind
  unfold oddVal; rw [← e]; exact this

end DLBAParity.HwDec6.Close

namespace DLBAParity.HwDec6.Close
open DLBAParity DLBAParity.HwDec6.Final

theorem pthr_le_odd (n : Nat) (hn : 7 ≤ n) : 2 ^ (n + 4) + 2 * n + 11 ≤ oddVal n := by
  unfold oddVal
  have hP : 2 ^ 7 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hnP : n < 2 ^ n := Nat.lt_two_pow_self
  have hsq : 49 ≤ n * n := Nat.mul_le_mul hn hn
  have h50 : 50 * 2 ^ n ≤ (n * n + 1) * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
  have e : 2 ^ (n + 4) = 16 * 2 ^ n := by rw [Nat.pow_add]; omega
  omega

theorem pthr_le_even (n : Nat) (hn : 7 ≤ n) : 2 ^ (n + 4) + 2 * n + 11 ≤ evenVal n := by
  unfold evenVal
  have hsq : 49 ≤ n * n := Nat.mul_le_mul hn hn
  have hP : 2 ^ 7 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have h50 : 17 * 2 ^ n ≤ (n * n + n - 4) * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
  have e : 2 ^ (n + 4) = 16 * 2 ^ n := by rw [Nat.pow_add]; omega
  omega

/-- Small horizons never suffice for n ≥ 7 (unconditional). -/
theorem lb (n : Nat) (hn : 7 ≤ n) (R : Nat) (hR : R < 2 ^ (n + 4) + 2 * n + 11) : ¬ HaltsWithin n R := by
  intro hw
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have := (hw_even (2 * k) R (by omega) (by omega)).1 hw
    have := pthr_le_even (2 * k) hn
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have h := hw (by omega) _ _ (odd_lower k (by omega))
    have := pthr_le_odd (2 * k + 1) hn
    omega

noncomputable def vv (hBE : Targets.BBExists) (k : Nat) : Nat :=
  if h : 1 ≤ k then Classical.choose (hBE k h) else 0

theorem vv_spec (hBE : Targets.BBExists) (k : Nat) (h : 1 ≤ k) : IsBB k (vv hBE k) := by
  unfold vv; rw [dif_pos h]; exact Classical.choose_spec (hBE k h)

/-- **DP-038** `HaltsWithinWork0DeciderUnary`, from DP-001 and DP-002. -/
theorem dp038 (hHB : Targets.HaltBound) (hBE : Targets.BBExists) : Targets.HaltsWithinWork0DeciderUnary :=
  dp038_of hHB (vv hBE) (fun k h1 _ => vv_spec hBE k h1) lb

/-- **DP-033** `HaltsWithinDeciderUnary` (via S3: work-cell answer ⇒ halting answer). -/
theorem dp033 (hHB : Targets.HaltBound) (hBE : Targets.BBExists) : Targets.HaltsWithinDeciderUnary :=
  HwDecW0H.unary_of_work0 (dp038 hHB hBE)

end DLBAParity.HwDec6.Close
