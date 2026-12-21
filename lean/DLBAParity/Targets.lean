import DLBAParity.Machine
/-!
# DLBA parity: the targets

The question (proposed by opfromthestart): can ONE deterministic linear bounded
automaton, with a fixed number of states and any tape length, tell from `n` written
in unary whether the busy beaver value `BB_DLBA(n, 2)` is odd, by halting exactly
then?

Every champion found so far has an odd value: 3, 19, 81, 267, 831, 2045, 5115, 13841
for n = 1 … 8 (the first three are reported exact, the others are lower bounds).

The board also asks about the champion runtime as the tape grows (DP-030, DP-031, DP-039) and
about the predicate of `BB_DLBA n R` — every halting n-state machine halts within `R`
steps — in two input encodings of `R` (DP-032, DP-033). Each decision question also
has a `Work0` version (DP-034 … DP-038): the machine halts on every input and writes
the truth value on the first work cell.

A proof of target `T` is `theorem DLBAParity.Solved.T : DLBAParity.Targets.T` in
`lean/DLBAParity/Proofs/T.lean`. It is accepted automatically if Lean checks it.
-/
namespace DLBAParity
/-- Swap two states of a machine (everywhere they occur). -/
def swapState {n : Nat} (i j : Fin n) (M : Machine n) : Machine n where
  δ q c :=
    let sw := fun x : Fin n => if x = i then j else if x = j then i else x
    (M.δ (sw q) c).map (fun e => (sw e.1, e.2.1, e.2.2))

/-- The machine halts after exactly `t` steps with the head on cell `p`. -/
def HaltsAtCell {q : Nat} (M : Machine q) (c : Config q) (t p : Nat) : Prop :=
  ∃ c', run M t c = some c' ∧ step M c' = none ∧ c'.head = p

namespace Targets

/-! ## The busy beaver exists -/

/-- Task DP-001. A halting run from the busy beaver start takes fewer steps than there
are configurations: `n` states × `n + 2` head cells × `2ⁿ` tapes. -/
def HaltBound : Prop :=
  ∀ (n : Nat) (h : 0 < n) (M : Machine n) (t : Nat),
    HaltsAt M (bbStart n h) t → t < n * (n + 2) * 2 ^ n

/-- Task DP-002. The busy beaver value exists for every `n ≥ 1`. -/
def BBExists : Prop := ∀ n, 1 ≤ n → ∃ v, IsBB n v

/-- Task DP-003. Bridge: the step bound gives `BBExists` (some machine halts at once,
and the halting times are bounded, so there is a largest one). -/
def BBExistsFromBound : Prop := HaltBound → BBExists

/-! ## Exact values -/

/-- Task DP-004. BB_DLBA(1, 2) = 3. -/
def BB1 : Prop := IsBB 1 3

/-- Task DP-005. BB_DLBA(2, 2) = 19. -/
def BB2 : Prop := IsBB 2 19

/-- Task DP-006. BB_DLBA(3, 2) = 81 (reported by opfromthestart's search). -/
def BB3 : Prop := IsBB 3 81

/-- Task DP-007. BB_DLBA(4, 2) is odd (the best machine known runs 267 steps). -/
def BB4Odd : Prop := BBOdd 4

/-! ## Deciding by halting -/

/-- Task DP-008. A property that is eventually constant can be decided by halting (one
machine counts up to the threshold and handles the finitely many small cases). -/
def EventuallyDecides : Prop :=
  ∀ (f : Nat → Prop) (N : Nat) (b : Prop), (∀ n, N ≤ n → (f n ↔ b)) → HaltDecides f

/-- Task DP-009. Deciding by halting is closed under negation: from a machine that
halts exactly when `f n`, build one that halts exactly when not. (It has to notice
when the first machine runs forever, in the same linear space; Sipser's method for
space-bounded machines is one route.) -/
def NegationClosed : Prop :=
  ∀ f : Nat → Prop, HaltDecides f → HaltDecides (fun n => ¬ f n)

/-! ## The parity -/

/-- Task DP-010. The strong conjecture behind the data: BB_DLBA(n, 2) is odd for
every `n ≥ 1`. -/
def AlwaysOdd : Prop := ∀ n, 1 ≤ n → BBOdd n

/-- Task DP-011. Weaker: the parity of BB_DLBA(n, 2) is eventually constant. -/
def EventuallyConstantParity : Prop := ∃ (N : Nat) (b : Prop), ∀ n, N ≤ n → (BBOdd n ↔ b)

/-- Task DP-012. MAIN: one machine halts on unary `n` exactly when BB_DLBA(n, 2) is odd. -/
def ParityDecider : Prop := HaltDecides BBOdd

/-- Task DP-013. The even version: one machine halts exactly when BB_DLBA(n, 2) is even. -/
def EvenParityDecider : Prop := HaltDecides BBEven

/-- Task DP-014. Bridge: eventual constancy of the parity gives the main target. -/
def ParityFromEventual : Prop :=
  EventuallyDecides → EventuallyConstantParity → ParityDecider

/-- Task DP-015. Bridge: closure under negation turns the odd decider into the even one
(each `n ≥ 1` has exactly one busy beaver value, so even means not odd). -/
def EvenFromOdd : Prop :=
  NegationClosed → BBExists → ParityDecider → EvenParityDecider

/-! ## Why the values are odd

Every step moves the head one cell, so after `t` steps the head is on a cell of the
parity of `t + 1`. A machine that halts on the left end marker (cell 0) therefore halts
at an odd time, and one that halts on the right end marker (cell `n + 1`) at a time of
the parity of `n`. Every champion found so far halts on an end marker, and for 1–3
states the longest runs that halt anywhere else are much shorter (3 states: at most 56
steps in the interior, against 81). -/

/-- Task DP-016. Head parity: after `t` steps from the busy beaver start, the head is on
a cell of the parity of `t + 1`. -/
def HeadParity : Prop :=
  ∀ (n : Nat) (h : 0 < n) (M : Machine n) (t : Nat) (c : Config n),
    run M t (bbStart n h) = some c → c.head % 2 = (t + 1) % 2

/-- Task DP-017. Champions never halt in the interior: a machine that halts with the
head on a work cell is beaten by some machine that halts later. -/
def InteriorHaltsShorter : Prop :=
  ∀ (n : Nat) (h : 0 < n) (M : Machine n) (t p : Nat),
    HaltsAtCell M (bbStart n h) t p → 1 ≤ p → p ≤ n →
    ∃ (M' : Machine n) (t' : Nat), HaltsAt M' (bbStart n h) t' ∧ t < t'

/-- Task DP-018. For an even number of states, champions never halt on the right end
marker: such a machine is beaten by some machine that halts later. -/
def RightEndEvenShorter : Prop :=
  ∀ (n : Nat) (h : 0 < n) (M : Machine n) (t : Nat),
    n % 2 = 0 → HaltsAtCell M (bbStart n h) t (n + 1) →
    ∃ (M' : Machine n) (t' : Nat), HaltsAt M' (bbStart n h) t' ∧ t < t'

/-- Task DP-019. Bridge: head parity and the two "champions halt at an even cell" facts
give `AlwaysOdd`. -/
def OddFromEndMarkers : Prop :=
  HeadParity → InteriorHaltsShorter → RightEndEvenShorter → BBExists → AlwaysOdd

/-! ## BB_DLBA(3, 2) = 81 in eight pieces

A tree-normal-form search over 3-state machines has 20.4 million nodes. Split it by the
machine's first transition (state 0 reading the blank first cell). States 1 and 2 play
the same role, so after `StateSwap` only next states 0 and 1 are needed: eight pieces of
1.0 to 2.7 million nodes each. -/

/-- Task DP-020. Swapping two states other than the start state does not change when a
machine halts from the busy beaver start. -/
def StateSwap : Prop :=
  ∀ (n : Nat) (h : 0 < n) (M : Machine n) (i j : Fin n) (t : Nat),
    i ≠ ⟨0, h⟩ → j ≠ ⟨0, h⟩ →
    (HaltsAt (swapState i j M) (bbStart n h) t ↔ HaltsAt M (bbStart n h) t)

/-- The 3-state machines whose first move (state 0 on the blank first cell) goes to
state `q`, writes `b` and moves `d` all halt within 81 steps, if they halt. -/
def BB3From (q : Fin 3) (b : Fin 2) (d : Dir) : Prop :=
  ∀ M : Machine 3, M.δ 0 (.work 0) = some (q, .work b, d) →
    ∀ t, HaltsAt M (bbStart 3 (by decide)) t → t ≤ 81

/-- Task DP-021. First move: stay in state 0, write 0, move left (1.0 million nodes). -/
def BB3A0L : Prop := BB3From 0 0 .L
/-- Task DP-022. First move: stay in state 0, write 0, move right (1.0 million nodes). -/
def BB3A0R : Prop := BB3From 0 0 .R
/-- Task DP-023. First move: stay in state 0, write 1, move left (2.4 million nodes). -/
def BB3A1L : Prop := BB3From 0 1 .L
/-- Task DP-024. First move: stay in state 0, write 1, move right (1.6 million nodes). -/
def BB3A1R : Prop := BB3From 0 1 .R
/-- Task DP-025. First move: go to state 1, write 0, move left (1.1 million nodes). -/
def BB3B0L : Prop := BB3From 1 0 .L
/-- Task DP-026. First move: go to state 1, write 0, move right (1.3 million nodes). -/
def BB3B0R : Prop := BB3From 1 0 .R
/-- Task DP-027. First move: go to state 1, write 1, move left (2.7 million nodes). -/
def BB3B1L : Prop := BB3From 1 1 .L
/-- Task DP-028. First move: go to state 1, write 1, move right (2.0 million nodes). -/
def BB3B1R : Prop := BB3From 1 1 .R

/-- Task DP-029. Bridge: the eight pieces and `StateSwap` give `BB3` (the champion gives
81 from below, `champion3_halts`; a first move that is undefined or writes the wrong kind
of symbol halts at once). -/
def BB3FromPieces : Prop :=
  StateSwap → BB3A0L → BB3A0R → BB3A1L → BB3A1R → BB3B0L → BB3B0R → BB3B1L → BB3B1R → BB3

/-! ## Champion runtime laws

The champion on a tape of length `L` is the n-state machine with the longest halting
run on `L` blank cells; its runtime is the busy beaver value with the tape length and
the state count separated. The measured champions follow laws such as
`(4L + 6)·2^L − 1` as `L` grows (see `ChampLawAt` and `ChampAlpha` in `Machine.lean`). -/

/-- Task DP-030. The measured 5-state champion law: on infinitely many tape lengths
`L`, the longest halting run of a 5-state machine on `L` blank cells is exactly
`(4L+6)·2^L − 1`. -/
def ChampionLaw5 : Prop := ∀ N, ∃ L, N ≤ L ∧ ChampLawAt 5 L 4 6 0 (-1)

/-- Task DP-039. The measured 6-state champion law: on infinitely many tape lengths
`L`, the longest halting run of a 6-state machine on `L` blank cells is exactly
`(4L+8)·2^L − 3`. -/
def ChampionLaw6 : Prop := ∀ N, ∃ L, N ≤ L ∧ ChampLawAt 6 L 4 8 0 (-3)

/-- Task DP-031 (speculative: `ChampAlpha` quantifies over infinitely many tape lengths
and over all machines, so this may well be false). The two-number predicate
`ChampAlpha n α` is DLBA-decidable by
halting: one fixed machine halts on the unary pair input `(n, α)` exactly when
`ChampAlpha n α` holds, for every `n ≥ 1`. -/
def ChampAlphaDecider : Prop := HaltDecidesPair ChampAlpha

/-! ## The predicate of BB_DLBA n R

`HaltsWithin n R` says that every n-state machine that halts from the blank tape
halts in at most `R` steps. Two tasks ask for a DLBA deciding it, with the second
input written in binary and in unary. -/

/-- Task DP-032. `HaltsWithin n R` is DLBA-decidable by halting with `n` in unary and
`R` in binary: one fixed machine halts on the binary pair input `(n, R)` exactly when
every halting n-state machine halts in at most `R` steps, for every `n ≥ 1`. -/
def HaltsWithinDeciderBinary : Prop :=
  ∃ (q : Nat) (h : 0 < q) (M : Machine q),
    ∀ n R, 1 ≤ n → (Halts M (pairBinaryInput q h n R) ↔ HaltsWithin n R)

/-- Task DP-033. `HaltsWithin n R` is DLBA-decidable by halting with `n` and `R` both
in unary: one fixed machine halts on the unary pair input `(n, R)` exactly when every
halting n-state machine halts in at most `R` steps, for every `n ≥ 1`. -/
def HaltsWithinDeciderUnary : Prop := HaltDecidesPair HaltsWithin

/-! ## Deciding by the first work cell

The `Work0` versions of the deciding targets ask for a machine that halts on EVERY
input and writes the truth value on the first work cell (`1` for true, `0` for false),
not one that halts only on the true inputs. -/

/-- Task DP-034. The Work0 version of `ParityDecider`: one machine halts on every
unary `n` and leaves `1` in the first work cell exactly when `BB_DLBA(n, 2)` is odd
(`0` otherwise). -/
def ParityWork0Decider : Prop := Work0Decides BBOdd

/-- Task DP-035. The Work0 version of `EvenParityDecider`: one machine halts on every
unary `n` and leaves `1` in the first work cell exactly when `BB_DLBA(n, 2)` is even
(`0` otherwise). -/
def EvenParityWork0Decider : Prop := Work0Decides BBEven

/-- Task DP-036 (speculative, like DP-031). The Work0 version of `ChampAlphaDecider`:
one machine halts on every
unary pair input `(n, α)` and leaves `1` in the first work cell exactly when
`ChampAlpha n α` holds (`0` otherwise). -/
def ChampAlphaWork0Decider : Prop := Work0DecidesPair ChampAlpha

/-- Task DP-037. The Work0 version of `HaltsWithinDeciderBinary`: one machine halts on
every binary pair input `(n, R)` and leaves `1` in the first work cell exactly when
`HaltsWithin n R` holds (`0` otherwise). -/
def HaltsWithinWork0DeciderBinary : Prop :=
  ∃ (q : Nat) (h : 0 < q) (M : Machine q),
    ∀ n R, 1 ≤ n →
      (HaltsWithin n R → HaltsWithWork0 M (pairBinaryInput q h n R) 1) ∧
      (¬ HaltsWithin n R → HaltsWithWork0 M (pairBinaryInput q h n R) 0)

/-- Task DP-038. The Work0 version of `HaltsWithinDeciderUnary`: one machine halts on
every unary pair input `(n, R)` and leaves `1` in the first work cell exactly when
`HaltsWithin n R` holds (`0` otherwise). -/
def HaltsWithinWork0DeciderUnary : Prop := Work0DecidesPair HaltsWithin

end Targets
end DLBAParity
