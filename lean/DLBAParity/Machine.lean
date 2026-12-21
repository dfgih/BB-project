/-!
# DLBA parity: the machine model

Deterministic linear bounded automata (DLBAs) with two work symbols, in core Lean.

* The tape is a row of work cells between two permanent end markers. Cell 0 is the
  left end marker, cells `1 … k` are the work cells, cell `k + 1` is the right end
  marker. The head never leaves the cells `0 … k + 1`.
* Reading an end marker, a machine must write the same end marker back; reading a
  work cell, it must write a work symbol. Moving off the tape, writing the wrong
  kind of symbol, or an undefined entry all mean the machine has no next step: it
  halts.
* `BB` in this project: the busy beaver of n-state machines started in state 0 on
  `n` blank work cells (the tape length equals the number of states).

Proposed by opfromthestart (pull request #24); ported to core Lean so the whole
repository builds with one toolchain and no Mathlib.
-/
namespace DLBAParity

/-- What a cell can hold: the left end marker, a work symbol (0 = blank), or the
right end marker. -/
inductive Cell
  | lend
  | work (a : Fin 2)
  | rend
  deriving DecidableEq, Repr

/-- Head moves: left or right (no staying put). -/
inductive Dir
  | L
  | R
  deriving DecidableEq, Repr

/-- A machine with `q` states. `none` is an undefined entry (the machine halts). -/
structure Machine (q : Nat) where
  δ : Fin q → Cell → Option (Fin q × Cell × Dir)

/-- A configuration: state, head cell (0 = left end marker), and the work cells. -/
structure Config (q : Nat) where
  state : Fin q
  head : Nat
  tape : List (Fin 2)
  deriving DecidableEq, Repr

/-- The cell under the head. -/
def read {q : Nat} (c : Config q) : Cell :=
  if c.head = 0 then .lend
  else match c.tape[c.head - 1]? with
    | some a => .work a
    | none => .rend

/-- One step, or `none` if the machine has no next step (it halts). -/
def step {q : Nat} (M : Machine q) (c : Config q) : Option (Config q) :=
  match M.δ c.state (read c) with
  | none => none
  | some (q', s, d) =>
    let tape? : Option (List (Fin 2)) :=
      match read c, s with
      | .lend, .lend => some c.tape
      | .rend, .rend => some c.tape
      | .work _, .work b => some (c.tape.set (c.head - 1) b)
      | _, _ => none
    match tape?, d with
    | none, _ => none
    | some t, .L => if c.head = 0 then none else some ⟨q', c.head - 1, t⟩
    | some t, .R => if c.head ≤ c.tape.length then some ⟨q', c.head + 1, t⟩ else none

/-- `t` steps, or `none` if the machine halted before taking them all. -/
def run {q : Nat} (M : Machine q) : Nat → Config q → Option (Config q)
  | 0, c => some c
  | t + 1, c => (step M c).bind (run M t)

/-- The machine halts after exactly `t` steps: it takes `t` steps and then has no
next step. -/
def HaltsAt {q : Nat} (M : Machine q) (c : Config q) (t : Nat) : Prop :=
  ∃ c', run M t c = some c' ∧ step M c' = none

/-- The machine eventually halts. -/
def Halts {q : Nat} (M : Machine q) (c : Config q) : Prop := ∃ t, HaltsAt M c t

/-- The machine halts on `c` with the first work cell (tape index 0, cell 1 of the
tape) holding `b`. -/
def HaltsWithWork0 {q : Nat} (M : Machine q) (c : Config q) (b : Fin 2) : Prop :=
  ∃ t c', run M t c = some c' ∧ step M c' = none ∧ c'.tape[0]? = some b

/-- The start for the busy beaver: state 0, head on the first of `n` blank cells. -/
def bbStart (n : Nat) (h : 0 < n) : Config n := ⟨⟨0, h⟩, 1, List.replicate n 0⟩

/-- The start on a tape with `L` blank work cells: state 0, head on the first work
cell. `bbStart n h` is the case `L = n`. -/
def bbStartL (n L : Nat) (h : 0 < n) : Config n := ⟨⟨0, h⟩, 1, List.replicate L 0⟩

/-- The predicate of `BB_DLBA n R`: every n-state machine that halts from the blank
tape (the start `bbStart`) halts in at most `R` steps. (So `R` is at least the busy
beaver value of `n` states.) -/
def HaltsWithin (n R : Nat) : Prop :=
  ∀ (h : 0 < n) (M : Machine n) (t : Nat), HaltsAt M (bbStart n h) t → t ≤ R

/-- `v` is the busy beaver value for `n` states (`n ≥ 1`): some `n`-state machine
halts after exactly `v` steps from `bbStart`, and none halts later. -/
def IsBB (n v : Nat) : Prop :=
  ∃ h : 0 < n, (∃ M : Machine n, HaltsAt M (bbStart n h) v) ∧
    ∀ (M : Machine n) (t : Nat), HaltsAt M (bbStart n h) t → t ≤ v

/-- The busy beaver value for `n` states is odd. -/
def BBOdd (n : Nat) : Prop := ∃ v, IsBB n v ∧ v % 2 = 1

/-- The busy beaver value for `n` states is even. -/
def BBEven (n : Nat) : Prop := ∃ v, IsBB n v ∧ v % 2 = 0

/-- Unary input: `n` ones and two blanks, head on the first cell, state 0. -/
def unaryInput (q : Nat) (h : 0 < q) (n : Nat) : Config q :=
  ⟨⟨0, h⟩, 1, List.replicate n 1 ++ [0, 0]⟩

/-- A property of positive numbers is DLBA-decidable by halting: ONE machine (a fixed
number of states, any tape length) halts on the unary input `n` exactly when `f n`
holds, for every `n ≥ 1`. -/
def HaltDecides (f : Nat → Prop) : Prop :=
  ∃ (q : Nat) (h : 0 < q) (M : Machine q), ∀ n, 1 ≤ n → (Halts M (unaryInput q h n) ↔ f n)

/-- A property of positive numbers is DLBA-decidable on the first work cell: ONE
machine (a fixed number of states, any tape length) halts on every unary input `n`,
and the first work cell then holds `1` when `f n` holds and `0` when it does not, for
every `n ≥ 1`. Unlike `HaltDecides`, the machine must halt on every input. -/
def Work0Decides (f : Nat → Prop) : Prop :=
  ∃ (q : Nat) (h : 0 < q) (M : Machine q),
    ∀ n, 1 ≤ n →
      (f n → HaltsWithWork0 M (unaryInput q h n) 1) ∧
      (¬ f n → HaltsWithWork0 M (unaryInput q h n) 0)

/-- Unary input for two numbers: `n` ones, a separating blank, `k` ones, then two
blanks; head on the first cell, state 0. -/
def pairUnaryInput (q : Nat) (h : 0 < q) (n k : Nat) : Config q :=
  ⟨⟨0, h⟩, 1, List.replicate n 1 ++ [0] ++ List.replicate k 1 ++ [0, 0]⟩

/-- The binary digits of `R`, most significant bit first; `0` has no digits. The
fuel `R` is enough because dividing by 2 shrinks a positive number. -/
def binaryDigitsAux : Nat → Nat → List (Fin 2)
  | 0, _ => []
  | f + 1, R =>
    if R = 0 then [] else
      binaryDigitsAux f (R / 2) ++ [if R % 2 = 1 then (1 : Fin 2) else 0]

/-- The binary digits of `R`, most significant bit first; `0` has no digits. -/
def binaryDigits (R : Nat) : List (Fin 2) := binaryDigitsAux R R

/-- Binary input for two numbers: `n` ones (n in unary), a separating blank, then the
binary digits of `R` (most significant bit first) up to the right end marker; head on
the first cell, state 0. Unlike `unaryInput` and `pairUnaryInput`, no spare blank cells
follow the input: the tape has exactly `n + 1 + (binaryDigits R).length` cells. -/
def pairBinaryInput (q : Nat) (h : 0 < q) (n R : Nat) : Config q :=
  ⟨⟨0, h⟩, 1, List.replicate n 1 ++ [0] ++ binaryDigits R⟩

/-- A two-number property is DLBA-decidable by halting on the unary pair input: ONE
machine (a fixed number of states, any tape length) halts on `(n, k)` exactly when
`f n k` holds, for every `n ≥ 1`. -/
def HaltDecidesPair (f : Nat → Nat → Prop) : Prop :=
  ∃ (q : Nat) (h : 0 < q) (M : Machine q),
    ∀ n k, 1 ≤ n → (Halts M (pairUnaryInput q h n k) ↔ f n k)

/-- A two-number property is DLBA-decidable on the first work cell on the unary pair
input: ONE machine halts on every unary pair input `(n, k)`, and the first work cell
then holds `1` when `f n k` holds and `0` when it does not, for every `n ≥ 1`. -/
def Work0DecidesPair (f : Nat → Nat → Prop) : Prop :=
  ∃ (q : Nat) (h : 0 < q) (M : Machine q),
    ∀ n k, 1 ≤ n →
      (f n k → HaltsWithWork0 M (pairUnaryInput q h n k) 1) ∧
      (¬ f n k → HaltsWithWork0 M (pairUnaryInput q h n k) 0)

/-- The value of a champion runtime law `(α*L+β)*2^L+γ*L+δ` at tape length `L`, as
an integer (the measured laws have negative `γ` or `δ`, e.g. `(4L+6)*2^L - 1`). -/
def lawValue (α : Nat) (β γ δ : Int) (L : Nat) : Int :=
  ((α : Int) * (L : Int) + β) * ((2 ^ L : Nat) : Int) + γ * (L : Int) + δ

/-- The formula `(α*L+β)*2^L+γ*L+δ` is the champion runtime at tape length `L`:
every halting run of an `n`-state machine on a tape of `L` blank cells takes at most
the formula's value, and some run attains it. -/
def ChampLawAt (n L : Nat) (α : Nat) (β γ δ : Int) : Prop :=
  (∀ (h : 0 < n) (M : Machine n) (t : Nat), HaltsAt M (bbStartL n L h) t →
    (t : Int) ≤ lawValue α β γ δ L) ∧
  (∃ (h : 0 < n) (M : Machine n) (t : Nat), HaltsAt M (bbStartL n L h) t ∧
    lawValue α β γ δ L = (t : Int))

/-- The two-number predicate `ChampAlpha n α`: the runtime of the BB_DLBA(n, 2)
champion on a tape of length `L` matches `(α*L+β)*2^L+γ*L+δ` for infinitely many `L`
for some choice of `β, γ, δ`, and `α` is the largest value that does so. -/
def ChampAlpha (n α : Nat) : Prop :=
  (∃ (β γ δ : Int), ∀ N, ∃ L, N ≤ L ∧ ChampLawAt n L α β γ δ) ∧
  (∀ α' : Nat, (∃ (β γ δ : Int), ∀ N, ∃ L, N ≤ L ∧ ChampLawAt n L α' β γ δ) → α' ≤ α)

end DLBAParity
