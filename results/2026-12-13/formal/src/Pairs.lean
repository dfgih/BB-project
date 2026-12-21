/-
  BB/TM.lean
  Exact, axiom-free operational semantics for n-state, m-symbol Turing Machines
  matching the standard bbchallenge.org Busy Beaver conventions.
-/

namespace BB

inductive Dir where
  | L : Dir
  | R : Dir
  deriving DecidableEq, Repr

/-- Transition output: write symbol, move direction, next state (`none` = halt `Z`). -/
structure Action where
  write : Nat
  dir   : Dir
  next  : Option Nat
  deriving DecidableEq, Repr

/-- A Turing machine transition table: `(state, symbol) -> Option Action`. -/
abbrev TM := Nat → Nat → Option Action

/-- Certificate that `tm` belongs to domain `BB(nStates, nSyms)`. -/
def ValidTM (nStates nSyms : Nat) (tm : TM) : Prop :=
  (∀ s sym, s < nStates → sym < nSyms →
    match tm s sym with
    | none => True
    | some act =>
        act.write < nSyms ∧
        match act.next with
        | none => True
        | some s' => s' < nStates) ∧
  (∀ s sym, (nStates ≤ s ∨ nSyms ≤ sym) → tm s sym = none)

/-- Machine configuration: state (`none` = halted), reversed left tape, head symbol, right tape.
    Empty list `[]` represents an infinite tail of blank (`0`) symbols. -/
structure Config where
  st    : Option Nat
  left  : List Nat
  cur   : Nat
  right : List Nat
  deriving DecidableEq, Repr

/-- Blank initial configuration `0^∞ A> 0^∞` (state A = 0). -/
def initConfig : Config :=
  { st := some 0, left := [], cur := 0, right := [] }

/-- Push symbol onto a blank-terminated tape half, maintaining canonical blank tails. -/
def cons0 (w : Nat) (xs : List Nat) : List Nat :=
  match w, xs with
  | 0, [] => []
  | w, xs => w :: xs

/-- Single Turing machine step. Returns `none` if already halted (`st = none`).
    An undefined transition (`tm q cur = none`) halts in 1 step (standard TNF `---`). -/
def step (tm : TM) (c : Config) : Option Config :=
  match c.st with
  | none => none
  | some q =>
    match tm q c.cur with
    | none => some { c with st := none }
    | some act =>
      match act.dir with
      | Dir.L =>
        match c.left with
        | [] => some { st := act.next, left := [], cur := 0, right := cons0 act.write c.right }
        | a :: l' => some { st := act.next, left := l', cur := a, right := cons0 act.write c.right }
      | Dir.R =>
        match c.right with
        | [] => some { st := act.next, left := cons0 act.write c.left, cur := 0, right := [] }
        | a :: r' => some { st := act.next, left := cons0 act.write c.left, cur := a, right := r' }

/-- Exact `t`-step execution. Returns `none` if the machine halted strictly before step `t`. -/
def steps (tm : TM) : Nat → Config → Option Config
  | 0, c => some c
  | t + 1, c =>
    match step tm c with
    | none => none
    | some c' => steps tm t c'

/-- Machine `tm` halts from `c0` in **exact** `t` steps. -/
def HaltsIn (tm : TM) (c0 : Config) (t : Nat) : Prop :=
  ∃ cf, steps tm t c0 = some cf ∧ cf.st = none

/-- Repeat symbol `s` `n` times and append `xs`. -/
def rep (n : Nat) (s : Nat) (xs : List Nat) : List Nat :=
  match n with
  | 0 => xs
  | k + 1 => s :: rep k s xs

/-! ### Basic Execution Lemmas -/

theorem steps_zero (tm : TM) (c : Config) : steps tm 0 c = some c := rfl

theorem steps_one (tm : TM) (c1 c2 : Config) (h : step tm c1 = some c2) :
    steps tm 1 c1 = some c2 := by
  simp [steps, h]

theorem steps_add (tm : TM) (t1 t2 : Nat) (c1 c2 c3 : Config)
    (h1 : steps tm t1 c1 = some c2) (h2 : steps tm t2 c2 = some c3) :
    steps tm (t1 + t2) c1 = some c3 := by
  induction t1 generalizing c1 with
  | zero =>
    simp [steps] at h1
    subst h1
    simpa [Nat.zero_add] using h2
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [steps] at h1 ⊢
    cases hs : step tm c1 with
    | none => rw [hs] at h1; contradiction
    | some cm =>
      rw [hs] at h1
      exact ih cm h1

theorem steps_succ (tm : TM) (t : Nat) (c1 c2 c3 : Config)
    (h1 : step tm c1 = some c2) (h2 : steps tm t c2 = some c3) :
    steps tm (t + 1) c1 = some c3 := by
  simp [steps, h1, h2]

theorem rep_zero (s : Nat) (xs : List Nat) : rep 0 s xs = xs := rfl

theorem rep_succ (n s : Nat) (xs : List Nat) : rep (n + 1) s xs = s :: rep n s xs := rfl

theorem rep_add (a b s : Nat) (xs : List Nat) :
    rep (a + b) s xs = rep a s (rep b s xs) := by
  induction a with
  | zero => simp [rep]
  | succ k ih =>
    rw [Nat.succ_add, rep_succ, rep_succ, ih]

theorem cons0_succ (w : Nat) (xs : List Nat) : cons0 (w + 1) xs = (w + 1) :: xs := rfl

theorem cons0_cons (w x : Nat) (xs : List Nat) : cons0 w (x :: xs) = w :: x :: xs := by
  cases w <;> rfl

theorem cons0_zero_nil : cons0 0 [] = [] := rfl

/-- Build a `Config` from state, reversed left tape `L`, and right tape `R`
    (with `R = []` meaning `cur = 0, right = []` and `R = a :: r'` meaning `cur = a, right = r'`). -/
def mkCfgR (st : Option Nat) (L R : List Nat) : Config :=
  match R with
  | [] => { st := st, left := L, cur := 0, right := [] }
  | a :: r' => { st := st, left := L, cur := a, right := r' }

/-- `Reaches tm c1 c2 t` means `tm` transitions from `c1` to `c2` in exact `t` steps. -/
abbrev Reaches (tm : TM) (c1 c2 : Config) (t : Nat) : Prop :=
  steps tm t c1 = some c2

theorem reaches_zero (tm : TM) (c : Config) : Reaches tm c c 0 := rfl

theorem reaches_trans {tm : TM} {c1 c2 c3 : Config} {t1 t2 : Nat}
    (h1 : Reaches tm c1 c2 t1) (h2 : Reaches tm c2 c3 t2) :
    Reaches tm c1 c3 (t1 + t2) :=
  steps_add tm t1 t2 c1 c2 c3 h1 h2

theorem rep_snoc_one (n s : Nat) (xs : List Nat) :
    rep n s (s :: xs) = s :: rep n s xs := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [rep, ih]

end BB
/-
  BB/FGH.lean
  Exact, axiom-free, structurally recursive (System T) Wainer Fast-Growing Hierarchy
  up to ω^2 · c + ω · a + b with standard fundamental sequences:
    f_0(n) = n + 1
    f_{α+1}(n) = f_α^n(n)
    f_ω(n) = f_n(n)
    f_{ω·(a+1)}(n) = f_{ω·a + n}(n)
    f_{ω^2·(c+1)}(n) = f_{ω^2·c + ω·n}(n)
-/

namespace BB

/-- `n`-fold composition of `g` applied to `x`: `g^n(x)`. -/
def iter (g : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => g (iter g n x)

/-- Successor step in FGH: `g ↦ (n ↦ g^n(n))`. -/
def fNext (g : Nat → Nat) (n : Nat) : Nat := iter g n n

/-- Finite addition of ordinals: `fPlus g b` applies `fNext` `b` times to `g`. -/
def fPlus (g : Nat → Nat) : Nat → Nat → Nat
  | 0 => g
  | b + 1 => fNext (fPlus g b)

/-- Diagonalization along a `Nat`-indexed family of functions: `(F_n(n))`. -/
def fDiag (F : Nat → Nat → Nat) (n : Nat) : Nat := F n n

/-- Adding `ω · a` above a base function `g`. -/
def fOmegaStep (g : Nat → Nat) : Nat → Nat → Nat
  | 0 => g
  | a + 1 => fDiag (fPlus (fOmegaStep g a))

/-- Adding `ω^2 · c` above a base function `g`. -/
def fOmega2Step (g : Nat → Nat) : Nat → Nat → Nat
  | 0 => g
  | c + 1 => fDiag (fOmegaStep (fOmega2Step g c))

/-- Base function `f_0(n) = n + 1`. -/
def fZero (n : Nat) : Nat := n + 1

/-- Finite levels `f_k(n)`. -/
def fFin (k : Nat) : Nat → Nat := fPlus fZero k

/-- Level `ω · a + b`: `f_{ω·a + b}(n)`. -/
def fOmegaMul (a b : Nat) : Nat → Nat := fPlus (fOmegaStep fZero a) b

/-- Level `ω^2 · c + ω · a + b`: `f_{ω^2·c + ω·a + b}(n)`. -/
def fOmega2 (c a b : Nat) : Nat → Nat := fPlus (fOmegaStep (fOmega2Step fZero c) a) b

/-! ### Standard Named Aliases -/

abbrev f_omega (n : Nat) : Nat := fOmegaMul 1 0 n
abbrev f_omega_plus (k n : Nat) : Nat := fOmegaMul 1 k n
abbrev f_omega_mul2 (n : Nat) : Nat := fOmegaMul 2 0 n
abbrev f_omega_mul2_plus (k n : Nat) : Nat := fOmegaMul 2 k n
abbrev f_omega2 (n : Nat) : Nat := fOmega2 1 0 0 n
abbrev f_omega2_plus (k n : Nat) : Nat := fOmega2 1 0 k n

/-! ### Definitional Sanity Checks of Standard FGH Equations -/

theorem f_0_eq (n : Nat) : fFin 0 n = n + 1 := rfl
theorem f_succ_eq (k n : Nat) : fFin (k + 1) n = iter (fFin k) n n := rfl
theorem f_omega_eq (n : Nat) : f_omega n = fFin n n := rfl
theorem f_omega_plus_succ_eq (k n : Nat) : f_omega_plus (k + 1) n = iter (f_omega_plus k) n n := rfl
theorem f_omega_mul2_eq (n : Nat) : f_omega_mul2 n = f_omega_plus n n := rfl
theorem f_omega_mul2_plus_succ_eq (k n : Nat) :
    f_omega_mul2_plus (k + 1) n = iter (f_omega_mul2_plus k) n n := rfl
theorem f_omega2_eq (n : Nat) : f_omega2 n = fOmegaMul n 0 n := rfl
theorem f_omega2_plus_succ_eq (k n : Nat) :
    f_omega2_plus (k + 1) n = iter (f_omega2_plus k) n n := rfl

/-! ### Iteration Lemmas -/

theorem iter_zero (g : Nat → Nat) (x : Nat) : iter g 0 x = x := rfl
theorem iter_succ (g : Nat → Nat) (n x : Nat) : iter g (n + 1) x = g (iter g n x) := rfl

theorem iter_add (g : Nat → Nat) (a b x : Nat) :
    iter g (a + b) x = iter g a (iter g b x) := by
  induction a with
  | zero => simp [iter]
  | succ k ih =>
    rw [Nat.succ_add, iter_succ, iter_succ, ih]

theorem iter_mono_arg (g : Nat → Nat) (hg : ∀ x y, x ≤ y → g x ≤ g y)
    (n : Nat) {x y : Nat} (hxy : x ≤ y) :
    iter g n x ≤ iter g n y := by
  induction n with
  | zero => exact hxy
  | succ k ih => exact hg _ _ ih

theorem iter_ge_self (g : Nat → Nat) (hg : ∀ x, x ≤ g x) (n x : Nat) :
    x ≤ iter g n x := by
  induction n with
  | zero => exact Nat.le_refl x
  | succ k ih => exact Nat.le_trans ih (hg _)

theorem iter_ge_add_pos (g : Nat → Nat) (hg : ∀ x, 1 ≤ x → x + 1 ≤ g x)
    (n x : Nat) (hx : 1 ≤ x) :
    x + n ≤ iter g n x := by
  induction n with
  | zero => exact Nat.le_refl x
  | succ k ih =>
    rw [iter_succ, ← Nat.add_assoc]
    have h1 : 1 ≤ iter g k x := Nat.le_trans (Nat.le_trans hx (Nat.le_add_right x k)) ih
    exact Nat.le_trans (Nat.add_le_add_right ih 1) (hg _ h1)

theorem iter_mono_steps (g : Nat → Nat) (hg : ∀ x, x ≤ g x)
    {n m : Nat} (hnm : n ≤ m) (x : Nat) :
    iter g n x ≤ iter g m x := by
  induction hnm with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans ih (hg _)

theorem iter_two_mul (g : Nat → Nat) (n x : Nat) :
    iter (fun y => g (g y)) n x = iter g (2 * n) x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, iter_succ, iter_succ, iter_succ, ih]

/-! ### Generic Monotonicity & Growth for Every FGH Combinator -/

structure FGHProps (g : Nat → Nat) : Prop where
  ge_self : ∀ n, n ≤ g n
  gt_pos  : ∀ n, 1 ≤ n → n + 1 ≤ g n
  mono    : ∀ x y, x ≤ y → g x ≤ g y

theorem fZero_props : FGHProps fZero where
  ge_self n := Nat.le_succ n
  gt_pos n _ := Nat.le_refl (n + 1)
  mono _ _ h := Nat.add_le_add_right h 1

theorem fNext_props {g : Nat → Nat} (hg : FGHProps g) : FGHProps (fNext g) where
  ge_self n := iter_ge_self g hg.ge_self n n
  gt_pos n hn :=
    Nat.le_trans (by omega : n + 1 ≤ n + n) (iter_ge_add_pos g hg.gt_pos n n hn)
  mono x y hxy :=
    Nat.le_trans
      (iter_mono_steps g hg.ge_self hxy x)
      (iter_mono_arg g hg.mono y hxy)

theorem fNext_ge {g : Nat → Nat} (hg : FGHProps g) (n : Nat) (hn : 1 ≤ n) :
    g n ≤ fNext g n := by
  cases n with
  | zero => cases hn
  | succ m =>
    show g (m + 1) ≤ g (iter g m (m + 1))
    exact hg.mono _ _ (iter_ge_self g hg.ge_self m (m + 1))

theorem fPlus_props {g : Nat → Nat} (hg : FGHProps g) (b : Nat) : FGHProps (fPlus g b) := by
  induction b with
  | zero => exact hg
  | succ k ih => exact fNext_props ih

theorem fPlus_mono_idx {g : Nat → Nat} (hg : FGHProps g) {b1 b2 : Nat} (hb : b1 ≤ b2)
    (n : Nat) (hn : 1 ≤ n) : fPlus g b1 n ≤ fPlus g b2 n := by
  induction hb with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans ih (fNext_ge (fPlus_props hg k) n hn)

theorem fDiag_props {F : Nat → Nat → Nat}
    (hF : ∀ k, FGHProps (F k))
    (hmono : ∀ k1 k2 n, 1 ≤ n → k1 ≤ k2 → F k1 n ≤ F k2 n) :
    FGHProps (fDiag F) where
  ge_self n := (hF n).ge_self n
  gt_pos n hn := (hF n).gt_pos n hn
  mono x y hxy := by
    cases x with
    | zero =>
      cases y with
      | zero => exact Nat.le_refl _
      | succ my =>
        exact Nat.le_trans ((hF 0).mono 0 (my + 1) (Nat.zero_le _))
          (hmono 0 (my + 1) (my + 1) (Nat.succ_pos my) (Nat.zero_le _))
    | succ mx =>
      have hy1 : 1 ≤ y := Nat.le_trans (Nat.succ_pos mx) hxy
      exact Nat.le_trans ((hF (mx + 1)).mono (mx + 1) y hxy)
        (hmono (mx + 1) y y hy1 hxy)

theorem fOmegaStep_props {g : Nat → Nat} (hg : FGHProps g) (a : Nat) :
    FGHProps (fOmegaStep g a) := by
  induction a with
  | zero => exact hg
  | succ a' ih =>
    exact fDiag_props (fun b => fPlus_props ih b) (fun _ _ n hn hb => fPlus_mono_idx ih hb n hn)

theorem fOmegaStep_mono_idx {g : Nat → Nat} (hg : FGHProps g) {a1 a2 : Nat} (ha : a1 ≤ a2)
    (n : Nat) (hn : 1 ≤ n) : fOmegaStep g a1 n ≤ fOmegaStep g a2 n := by
  induction ha with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    have hstep : fOmegaStep g k n ≤ fPlus (fOmegaStep g k) n n :=
      fPlus_mono_idx (fOmegaStep_props hg k) (Nat.zero_le n) n hn
    exact Nat.le_trans ih hstep

theorem fOmega2Step_props {g : Nat → Nat} (hg : FGHProps g) (c : Nat) :
    FGHProps (fOmega2Step g c) := by
  induction c with
  | zero => exact hg
  | succ c' ih =>
    exact fDiag_props (fun a => fOmegaStep_props ih a)
      (fun _ _ n hn ha => fOmegaStep_mono_idx ih ha n hn)

theorem fFin_props (k : Nat) : FGHProps (fFin k) := fPlus_props fZero_props k
theorem fOmegaMul_props (a b : Nat) : FGHProps (fOmegaMul a b) :=
  fPlus_props (fOmegaStep_props fZero_props a) b
theorem fOmega2_props (c a b : Nat) : FGHProps (fOmega2 c a b) :=
  fPlus_props (fOmegaStep_props (fOmega2Step_props fZero_props c) a) b

/-! ### Reusable Level-Climbing Lemma (`H^2 > f_α  ⟹  (H^n(c))^2 > f_{α+1}`) -/

theorem climb_level
    (H f : Nat → Nat) (c : Nat)
    (hc : 2 ≤ c)
    (hH_mono : ∀ x y, x ≤ y → H x ≤ H y)
    (hH_inc  : ∀ x, 2 ≤ x → x + 1 ≤ H x)
    (hH2_gt  : ∀ x, 2 ≤ x → f x < H (H x))
    (hH_ge3  : ∀ x, 2 ≤ x → 3 * x ≤ iter H x c)
    (hf_props : FGHProps f) :
    ∀ x, 2 ≤ x → fNext f x < iter H (iter H x c) c := by
  intro x hx
  have h1 : 3 * x ≤ iter H x c := hH_ge3 x hx
  have hH_self : ∀ y, 2 ≤ y → y ≤ H y := fun y hy => Nat.le_trans (Nat.le_succ y) (hH_inc y hy)
  have hiter_lb : ∀ k y, 2 ≤ y → 2 ≤ iter H k y := by
    intro k y hy
    induction k with
    | zero => exact hy
    | succ m ih => exact Nat.le_trans ih (hH_self _ ih)
  have h_steps : ∀ a b, a ≤ b → iter H a c ≤ iter H b c := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | @step k _ ih => exact Nat.le_trans ih (hH_self _ (hiter_lb k c hc))
  have h_ge3 : iter H (3 * x) c ≤ iter H (iter H x c) c := h_steps (3 * x) _ h1
  have h3x : 3 * x = 2 * x + x := by omega
  rw [h3x, iter_add] at h_ge3
  have hx_le : x ≤ iter H x c := Nat.le_trans (by omega : x ≤ 3 * x) h1
  have h_arg : iter H (2 * x) x ≤ iter H (2 * x) (iter H x c) :=
    iter_mono_arg H hH_mono (2 * x) hx_le
  have h_strict : ∀ k y, 1 ≤ k → 2 ≤ y → iter f k y < iter (fun z => H (H z)) k y := by
    intro k y hk hy
    cases k with
    | zero => cases hk
    | succ m =>
      have hle : ∀ j, 2 ≤ iter f j y ∧ iter f j y ≤ iter (fun z => H (H z)) j y := by
        intro j
        induction j with
        | zero => exact ⟨hy, Nat.le_refl y⟩
        | succ j' ihj =>
          refine ⟨Nat.le_trans ihj.1 (hf_props.ge_self _), ?_⟩
          have hstep1 : f (iter f j' y) ≤ f (iter (fun z => H (H z)) j' y) :=
            hf_props.mono _ _ ihj.2
          have hstep2 : f (iter (fun z => H (H z)) j' y) <
              H (H (iter (fun z => H (H z)) j' y)) :=
            hH2_gt _ (Nat.le_trans ihj.1 ihj.2)
          exact Nat.le_trans hstep1 (Nat.le_of_lt hstep2)
      have hm := hle m
      have hstep1 : f (iter f m y) ≤ f (iter (fun z => H (H z)) m y) :=
        hf_props.mono _ _ hm.2
      have hstep2 : f (iter (fun z => H (H z)) m y) <
          H (H (iter (fun z => H (H z)) m y)) :=
        hH2_gt _ (Nat.le_trans hm.1 hm.2)
      exact Nat.lt_of_le_of_lt hstep1 hstep2
  have hfin := h_strict x x (by omega) hx
  rw [iter_two_mul] at hfin
  exact Nat.lt_of_lt_of_le hfin (Nat.le_trans h_arg h_ge3)

/-- Strict domination preserved under positive iteration `iter f n y < iter H n y`. -/
theorem iter_strict_dom (H f : Nat → Nat) (b : Nat)
    (hdom : ∀ z, b ≤ z → f z < H z)
    (hf : FGHProps f) :
    ∀ n y, 1 ≤ n → b ≤ y → iter f n y < iter H n y := by
  intro n y hn hy
  cases n with
  | zero => cases hn
  | succ m =>
    have hle : ∀ j, b ≤ iter f j y ∧ iter f j y ≤ iter H j y := by
      intro j
      induction j with
      | zero => exact ⟨hy, Nat.le_refl y⟩
      | succ j' ihj =>
        refine ⟨Nat.le_trans ihj.1 (hf.ge_self _), ?_⟩
        have h1 := hf.mono _ _ ihj.2
        have h2 := hdom _ (Nat.le_trans ihj.1 ihj.2)
        exact Nat.le_trans h1 (Nat.le_of_lt h2)
    have hm := hle m
    have h1 := hf.mono _ _ hm.2
    have h2 := hdom _ (Nat.le_trans hm.1 hm.2)
    exact Nat.lt_of_le_of_lt h1 h2

/-- Single-step level-climbing lemma (`H > f_α  ⟹  H^{2x}(c) > f_{α+1}(x)`). -/
theorem climb_double (H f : Nat → Nat) (c : Nat) (hc : 1 ≤ c)
    (hmono : ∀ x y, x ≤ y → H x ≤ H y)
    (hinc : ∀ x, 1 ≤ x → x + 1 ≤ H x)
    (hdom : ∀ x, 1 ≤ x → f x < H x)
    (hf : FGHProps f) :
    ∀ x, 1 ≤ x → fNext f x < iter H (2 * x) c := by
  intro x hx
  have h2x : 2 * x = x + x := by omega
  rw [h2x, iter_add]
  have hbase : x ≤ iter H x c := by
    have h := iter_ge_add_pos H hinc x c hc
    omega
  have harg : iter H x x ≤ iter H x (iter H x c) := iter_mono_arg H hmono x hbase
  have hlt : iter f x x < iter H x x := iter_strict_dom H f 1 hdom hf x x hx hx
  exact Nat.lt_of_lt_of_le hlt harg

end BB

namespace BB.Compressed66
def count : List Nat → Nat
  | [] => 0
  | a :: tail => (if a = 0 then 0 else 1) + count tail
def score (c : Config) : Nat := count c.left + (if c.cur = 0 then 0 else 1) + count c.right
theorem countRep {s : Nat} (hs : s ≠ 0) (n : Nat) (w : List Nat) :
    count (rep n s w) = n + count w := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp [rep,count,hs,ih]; omega

private theorem pushCount (x : Nat) (l : List Nat) :
    count (cons0 x l) = (if x = 0 then 0 else 1) + count l := by
  cases x <;> cases l <;> simp [cons0,count]

private theorem oneStepScore (tm : TM) (c : Config) :
    match step tm c with
    | none => True
    | some d => score d ≤ score c+1 := by
  obtain ⟨st,left,x,right⟩ := c
  cases st with
  | none => trivial
  | some q =>
    cases a : tm q x with
    | none => simp [step,a,score]
    | some op =>
      obtain ⟨w,dir,nxt⟩ := op
      have small : (if w = 0 then 0 else 1) ≤ 1 := by split <;> decide
      cases dir <;> cases left <;> cases right <;>
        simp [step,a,score,pushCount,count] <;> omega

theorem stepsScore (tm : TM) (c d : Config) (t : Nat) (h : Reaches tm c d t) :
    score d ≤ score c+t := by
  induction t generalizing c with
  | zero =>
    change some c = some d at h
    cases h
    exact Nat.le_refl _
  | succ t ih =>
    cases a : step tm c with
    | none => simp [Reaches,steps,a] at h
    | some z =>
      have ht : Reaches tm z d t := by simpa only [Reaches,steps,a] using h
      have tail := ih z ht
      have head := oneStepScore tm c
      rw [a] at head
      omega

theorem blankScoreLeTime {tm : TM} {c : Config} {t : Nat} (run : Reaches tm initConfig c t) :
    score c ≤ t := by
  simpa [score,initConfig,count] using stepsScore tm initConfig c t run
end BB.Compressed66
/- 01 protocol. Names are logical, state NUMBERS are those of the A-start table. -/
namespace BB.Pairs
abbrev A := 3
abbrev B := 1
abbrev C := 2
abbrev D := 0
abbrev E := 4
abbrev Word := List Nat
structure Core (tm : TM) : Prop where
  D1 : tm D 1 = some ⟨3, Dir.L, some B⟩
  D3 : tm D 3 = some ⟨2, Dir.R, some D⟩
  D4 : tm D 4 = some ⟨4, Dir.L, some B⟩
  B0 : tm B 0 = some ⟨2, Dir.R, some A⟩
  B1 : tm B 1 = some ⟨3, Dir.R, some B⟩
  B2 : tm B 2 = some ⟨1, Dir.L, some C⟩
  B3 : tm B 3 = some ⟨2, Dir.R, some D⟩
  B4 : tm B 4 = some ⟨3, Dir.L, some E⟩
  C0 : tm C 0 = some ⟨3, Dir.R, some B⟩
  C1 : tm C 1 = some ⟨1, Dir.L, some B⟩
  C2 : tm C 2 = some ⟨3, Dir.L, some C⟩
  C3 : tm C 3 = some ⟨2, Dir.R, some C⟩
  C4 : tm C 4 = some ⟨4, Dir.L, some C⟩
  A0 : tm A 0 = some ⟨0, Dir.L, some E⟩
  A1 : tm A 1 = some ⟨3, Dir.R, some A⟩
  A3 : tm A 3 = some ⟨4, Dir.L, some C⟩
  A4 : tm A 4 = some ⟨3, Dir.L, some E⟩
  E0 : tm E 0 = some ⟨1, Dir.R, some B⟩
  E1 : tm E 1 = some ⟨0, Dir.L, some A⟩
  E2 : tm E 2 = some ⟨0, Dir.R, some E⟩
  E3 : tm E 3 = some ⟨1, Dir.L, some E⟩

def right (q : Nat) (L R : Word) : Config := mkCfgR (some q) L R
def left (q : Nat) (L R : Word) : Config :=
  match L with
  | [] => ⟨some q, [], 0, R⟩
  | x::xs => ⟨some q, xs, x, R⟩
def tag : Nat → Word
  | 0 => []
  | r+1 => 1 :: cons0 0 (tag r)
def X (r a k : Nat) (R : Word) := right D (rep (k+1) 2 (rep a 3 (tag r))) R
def I (r q : Nat) (R : Word) := right C (tag r) (2 :: rep q 3 R)

def Run (tm : TM) (a b : Config) : Prop := ∃ n, Reaches tm a b n
variable {tm : TM}
theorem Run.trans {a b c} (p : Run tm a b) (q : Run tm b c) : Run tm a c := by
  obtain ⟨_,hp⟩ := p
  obtain ⟨_,hq⟩ := q
  exact ⟨_,reaches_trans hp hq⟩
instance : Trans (Run tm) (Run tm) (Run tm) := ⟨Run.trans⟩

theorem stay (c) : Run tm c c := ⟨0,rfl⟩

theorem east {q x w p} (op : tm q x = some ⟨w, Dir.R, some p⟩) (L R : Word) :
    Run tm (right q L (x::R)) (right p (cons0 w L) R) := by
  refine ⟨1, steps_one _ _ _ ?_⟩
  cases R <;> simp [right,mkCfgR,step,op]

theorem west {q x w p} (op : tm q x = some ⟨w, Dir.L, some p⟩) (L R : Word) :
    Run tm (right q L (x::R)) (left p L (cons0 w R)) := by
  refine ⟨1, steps_one _ _ _ ?_⟩
  cases L <;> simp [right,mkCfgR,left,step,op]

theorem forward {q x w} (op : tm q x = some ⟨w+1, Dir.R, some q⟩) (n : Nat) (L R : Word) :
    Run tm (right q L (rep n x R)) (right q (rep n (w+1) L) R) := by
  induction n generalizing L with
  | zero => exact stay _
  | succ n ih =>
    have t := ih ((w+1)::L)
    rw [rep_snoc_one] at t
    exact (east op L (rep n x R)).trans t

theorem backward {q x w} (op : tm q x = some ⟨w+1, Dir.L, some q⟩) (n : Nat) (L R : Word) :
    Run tm (left q (rep n x L) R) (left q L (rep n (w+1) R)) := by
  induction n generalizing R with
  | zero => exact stay _
  | succ n ih =>
    have t := ih ((w+1)::R)
    rw [rep_snoc_one] at t
    exact (west op (rep n x L) R).trans t

end BB.Pairs
namespace BB.Pairs
/- 3LD3LB1RZ2RA4LB_2RD3RB1LC2RA3LE_3RB1LB3LC2RC4LC_0LE3RD4LE4LC3LE_1RB0LD0RE1LE2LA -/
def machine : TM
  | 0, 0 => some ⟨3, Dir.L, some 3⟩
  | 0, 1 => some ⟨3, Dir.L, some 1⟩
  | 0, 2 => some ⟨1, Dir.R, none⟩
  | 0, 3 => some ⟨2, Dir.R, some 0⟩
  | 0, 4 => some ⟨4, Dir.L, some 1⟩
  | 1, 0 => some ⟨2, Dir.R, some 3⟩
  | 1, 1 => some ⟨3, Dir.R, some 1⟩
  | 1, 2 => some ⟨1, Dir.L, some 2⟩
  | 1, 3 => some ⟨2, Dir.R, some 0⟩
  | 1, 4 => some ⟨3, Dir.L, some 4⟩
  | 2, 0 => some ⟨3, Dir.R, some 1⟩
  | 2, 1 => some ⟨1, Dir.L, some 1⟩
  | 2, 2 => some ⟨3, Dir.L, some 2⟩
  | 2, 3 => some ⟨2, Dir.R, some 2⟩
  | 2, 4 => some ⟨4, Dir.L, some 2⟩
  | 3, 0 => some ⟨0, Dir.L, some 4⟩
  | 3, 1 => some ⟨3, Dir.R, some 3⟩
  | 3, 2 => some ⟨4, Dir.L, some 4⟩
  | 3, 3 => some ⟨4, Dir.L, some 2⟩
  | 3, 4 => some ⟨3, Dir.L, some 4⟩
  | 4, 0 => some ⟨1, Dir.R, some 1⟩
  | 4, 1 => some ⟨0, Dir.L, some 3⟩
  | 4, 2 => some ⟨0, Dir.R, some 4⟩
  | 4, 3 => some ⟨1, Dir.L, some 4⟩
  | 4, 4 => some ⟨2, Dir.L, some 0⟩
  | _, _ => none
theorem core : Core machine := by constructor <;> rfl

private theorem small (x : Nat) (h : x<5) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
theorem valid : ValidTM 5 5 machine := by
  constructor
  · intro q x hq hx
    rcases small q hq with rfl|rfl|rfl|rfl|rfl <;>
      rcases small x hx with rfl|rfl|rfl|rfl|rfl <;> simp [machine]
  · intro q x h
    by_cases hq : q<5
    · obtain ⟨z,rfl⟩ : ∃ z,x=z+5 := ⟨x-5,by omega⟩
      rcases small q hq with rfl|rfl|rfl|rfl|rfl <;> rfl
    · obtain ⟨z,rfl⟩ : ∃ z,q=z+5 := ⟨q-5,by omega⟩
      rfl
def code : Word := [4,3,4,3,4,3,4,3,3,3,3,3,3,4,3,2,3]
set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
theorem entry : Reaches machine initConfig (X 0 1 1 code) 328 := by rfl

end BB.Pairs

namespace BB.Pairs
variable {tm : TM} (h : Core tm)
include h

theorem jump (r a k : Nat) (R : Word) :
    Run tm (X r a k (3::R)) (X r a (k+1) R) :=
  east h.D3 (rep (k+1) 2 (rep a 3 (tag r))) R

theorem jumps (r a q : Nat) (R : Word) :
    Run tm (X r a 0 (rep q 3 R)) (X r a q R) := by
  have t := forward h.D3 q (2::rep a 3 (tag r)) R
  rw [rep_snoc_one] at t
  exact t

theorem sweep (k a : Nat) (L R : Word) :
    Run tm (left B (rep (k+1) 2 (rep a 3 L)) R)
      (left B (rep (k+1) 2 L) (rep a 1 R)) := by
  induction a generalizing R with
  | zero => exact stay _
  | succ a ih =>
    let U := rep a 3 L
    have t := ih (1::R)
    rw [rep_snoc_one] at t
    exact (west h.B2 (rep k 2 (3::U)) R).trans
      ((backward h.C2 k (3::U) (1::R)).trans
      ((forward h.C3 (k+1) U (1::R)).trans
      ((west h.C1 (rep (k+1) 2 U) R).trans t)))

theorem dropCol {x w} (op : tm D x = some ⟨w+1, Dir.L, some B⟩)
    (r a k : Nat) (R : Word) :
    Run tm (X r a (k+1) (x::R)) (I r k (rep (a+1) 1 ((w+1)::R))) := by
  let L := tag r
  let T := rep a 1 ((w+1)::R)
  have t := backward h.C2 k (2::L) (1::T)
  rw [rep_snoc_one] at t
  exact (west op (rep (k+2) 2 (rep a 3 L)) R).trans
    ((sweep h (k+1) a L ((w+1)::R)).trans
    ((west h.B2 (rep (k+1) 2 L) T).trans t))

theorem startCol {x w} (op : tm D x = some ⟨w+1, Dir.L, some B⟩)
    (r a : Nat) (R : Word) :
    Run tm (X r a 0 (x::R)) (left C (tag r) (rep (a+1) 1 ((w+1)::R))) :=
  (west op (2::rep a 3 (tag r)) R).trans
    ((sweep h 0 a (tag r) ((w+1)::R)).trans
    (west h.B2 (tag r) (rep a 1 ((w+1)::R))))

theorem firstCol {x w} (op : tm D x = some ⟨w+1, Dir.L, some B⟩)
    (a : Nat) (R : Word) :
    Run tm (X 0 a 0 (x::R)) (right B (rep (a+2) 3 []) ((w+1)::R)) := by
  have t := forward h.B1 (a+1) [3] ((w+1)::R)
  rw [rep_snoc_one] at t
  exact (startCol h op 0 a R).trans
    ((east h.C0 [] (rep (a+1) 1 ((w+1)::R))).trans t)

theorem firstI (q : Nat) (R : Word) :
    Run tm (I 0 q R) (X 0 1 q R) := by
  let T := rep q 3 R
  exact (west h.C2 [] T).trans ((east h.C0 [] (3::T)).trans
    ((east h.B3 [3] T).trans (jumps h 0 1 q R)))

theorem firstOne (a : Nat) (R : Word) :
    Run tm (X 0 a 0 (1::R)) (X 0 (a+2) 0 R) :=
  (firstCol h h.D1 a R).trans (east h.B3 (rep (a+2) 3 []) R)

theorem firstFour (a : Nat) (R : Word) :
    Run tm (X 0 a 0 (4::R)) (X 1 (a+2) 0 R) :=
  (firstCol h h.D4 a R).trans ((west h.B4 (rep (a+2) 3 []) R).trans
    ((backward h.E3 (a+2) [] (3::R)).trans
    ((east h.E0 [] (rep (a+2) 1 (3::R))).trans
    ((forward h.B1 (a+2) [1] (3::R)).trans
    (east h.B3 (rep (a+2) 3 [1]) R)))))

omit h in
theorem blank (q : Nat) (L R : Word) : left q (cons0 0 L) R = right q L (0::R) := by
  cases L <;> rfl

theorem prevCol {x w} (op : tm D x = some ⟨w+1, Dir.L, some B⟩)
    (r a : Nat) (R : Word) :
    Run tm (X (r+1) a 0 (x::R)) (right A (rep (a+2) 3 (2::tag r)) ((w+1)::R)) := by
  let T := rep (a+2) 1 ((w+1)::R)
  have t : Run tm (left B (cons0 0 (tag r)) T) (right A (2::tag r) T) := by
    rw [blank]
    exact east h.B0 (tag r) T
  exact (startCol h op (r+1) a R).trans
    ((west h.C1 (cons0 0 (tag r)) (rep (a+1) 1 ((w+1)::R))).trans
    (t.trans (forward h.A1 (a+2) (2::tag r) ((w+1)::R))))

theorem mirrors (n j : Nat) (L R : Word) :
    Run tm (left C (rep n 3 L) (rep j 3 (4::R))) (left C L (rep (j+n) 3 (4::R))) := by
  induction n generalizing j with
  | zero => exact stay _
  | succ n ih =>
    have t := ih (j+1)
    rw [show j+1+n = j+(n+1) by omega] at t
    let U := rep n 3 L
    exact (forward h.C3 (j+1) U (4::R)).trans
      ((west h.C4 (rep (j+1) 2 U) R).trans ((backward h.C2 (j+1) U (4::R)).trans t))

theorem reflect3 (r n : Nat) (R : Word) :
    Run tm (right A (rep n 3 (2::tag r)) (3::R)) (I r n (4::R)) := by
  have t := mirrors h n 0 (2::tag r) R
  rw [Nat.zero_add] at t
  exact (west h.A3 (rep n 3 (2::tag r)) R).trans t

theorem prevI (r q : Nat) (R : Word) :
    Run tm (I (r+1) q R) (I r 1 (4::rep q 3 R)) := by
  let T := rep q 3 R
  have t : Run tm (left B (cons0 0 (tag r)) (1::3::T)) (right A (2::tag r) (1::3::T)) := by
    rw [blank]
    exact east h.B0 (tag r) (1::3::T)
  exact (west h.C2 (tag (r+1)) T).trans
    ((west h.C1 (cons0 0 (tag r)) (3::T)).trans
    (t.trans ((east h.A1 (2::tag r) (3::T)).trans (reflect3 h r 1 T))))
end BB.Pairs

namespace BB.Pairs

def zz : Nat → Word → Word
  | 0, R => R
  | n+1, R => 0::0::zz n R
theorem zz_snoc (n : Nat) (R : Word) : zz n (0::0::R) = zz (n+1) R := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [zz] at ih ⊢; rw [ih]

variable {tm : TM} (h : Core tm)
include h
theorem clearPair (r x : Nat) (R : Word) :
    Run tm (right E (cons0 0 (tag r)) (1::x::R)) (left E (tag r) (0::0::x::R)) := by
  have t := west h.E1 (cons0 0 (tag r)) (x::R)
  rw [blank] at t
  exact t.trans (west h.A0 (tag r) (0::x::R))

theorem clearAll (r x : Nat) (R : Word) :
    Run tm (left E (tag r) (x::R)) (left E [] (zz r (x::R))) := by
  induction r generalizing x R with
  | zero => exact stay _
  | succ r ih =>
    have t := ih 0 (0::x::R)
    rw [zz_snoc] at t
    exact (clearPair h r x R).trans t

theorem fillPair (r x : Nat) (R : Word) :
    Run tm (right B (tag r) (0::0::x::R)) (right B (tag (r+1)) (x::R)) :=
  (east h.B0 (tag r) (0::x::R)).trans
    ((west h.A0 (2::tag r) (x::R)).trans
    ((east h.E2 (tag r) (0::x::R)).trans
    (east h.E0 (cons0 0 (tag r)) (x::R))))

theorem fillAll (n r x : Nat) (R : Word) :
    Run tm (right B (tag r) (zz n (x::R))) (right B (tag (r+n)) (x::R)) := by
  induction n generalizing x R with
  | zero => exact stay _
  | succ n ih =>
    have t := ih 0 (0::x::R)
    rw [zz_snoc] at t
    exact t.trans (fillPair h (r+n) x R)

theorem prevFour (r a : Nat) (R : Word) :
    Run tm (X (r+1) a 0 (4::R)) (X (r+2) (a+1) 0 R) := by
  let T := rep a 1 (3::R)
  have c := clearAll h r 0 (0::1::T)
  rw [zz_snoc] at c
  have t := fillAll h (r+1) 1 1 T
  rw [show 1+(r+1) = r+2 by omega] at t
  have g := (prevCol h h.D4 r a R).trans
    ((west h.A4 (rep (a+2) 3 (2::tag r)) R).trans
    ((backward h.E3 (a+2) (2::tag r) (3::R)).trans
    ((east h.E2 (tag r) (1::1::T)).trans (clearPair h r 1 T))))
  exact (g.trans c).trans ((east h.E0 [] (zz (r+1) (1::T))).trans
    (t.trans ((forward h.B1 (a+1) (tag (r+2)) (3::R)).trans
    (east h.B3 (rep (a+1) 3 (tag (r+2))) R))))

end BB.Pairs
namespace BB.Pairs

def delta : Nat → Nat
  | 0 => 2
  | _+1 => 1

structure Row where
  seed : Nat
  base : Nat → Nat

def Row.col (u : Row) : Nat → Nat → Nat
  | 0, a => u.base a
  | k+1, a => iter (u.col k) (a+1) u.seed

def Row.down (u : Row) : Nat → Nat → Nat
  | 0, a => a
  | k+1, a => u.down k (u.col (k+1) a)

def row : Nat → Row
  | 0 => ⟨1,fun a => a+2⟩
  | r+1 =>
    let u := row r
    ⟨u.down 1 u.seed + delta r,fun a => u.down (a+2) u.seed + delta r⟩

def b (r : Nat) := (row r).seed
def W (r k : Nat) := (row r).col k
def G (r k : Nat) := (row r).down k
def carry (r k a : Nat) := G r k a + delta r

theorem nextSeed (r) : b (r+1) = carry r 1 (b r) := rfl
theorem nextBase (r a) : W (r+1) 0 a = carry r (a+2) (b r) := rfl
theorem nextCol (r k a) : W r (k+1) a = iter (W r k) (a+1) (b r) := rfl
theorem nextDown (r k a) : G r (k+1) a = G r k (W r (k+1) a) := rfl
theorem finishDown (r a) : G r 0 a = a := rfl

def Call (tm : TM) (r k : Nat) := ∀ a R, Run tm (X r a k (1::R)) (X r (W r k a) k R)
def Reset (tm : TM) (r : Nat) := ∀ q R, Run tm (I r q R) (X r (b r) q R)
def Advance (tm : TM) (r : Nat) :=
  ∀ a k R, Run tm (X r a k (4::R)) (X (r+1) (carry r k a) 0 R)

variable {tm : TM}
theorem multi {r k} (call : Call tm r k) (n a : Nat) (R : Word) :
    Run tm (X r a k (rep n 1 R)) (X r (iter (W r k) n a) k R) := by
  induction n generalizing a with
  | zero => exact stay _
  | succ n ih =>
    rw [iter_add]
    exact (call a (rep n 1 R)).trans (ih _)

variable (h : Core tm)
include h
theorem lower {r k x w} (reset : Reset tm r) (call : Call tm r k)
    (op : tm D x = some ⟨w+1,Dir.L,some B⟩) (a : Nat) (R : Word) :
    Run tm (X r a (k+1) (x::R)) (X r (W r (k+1) a) k ((w+1)::R)) :=
  (dropCol h op r a k R).trans
    ((reset k (rep (a+1) 1 ((w+1)::R))).trans (multi call (a+1) (b r) ((w+1)::R)))

theorem climb {r} (reset : Reset tm r) (base : Call tm r 0) (k : Nat) : Call tm r k := by
  induction k with
  | zero => exact base
  | succ k ih =>
    intro a R
    exact (lower h reset ih h.D1 a R).trans (jump h r (W r (k+1) a) k R)

theorem send {r} (reset : Reset tm r) (call : ∀ k, Call tm r k) : Advance tm r := by
  intro a k R
  induction k generalizing a with
  | zero =>
    cases r with
    | zero => exact firstFour h a R
    | succ r => exact prevFour h r a R
  | succ k ih =>
    exact (lower h reset (call k) h.D4 a R).trans (ih _)

theorem rows (r : Nat) : Reset tm r ∧ (∀ k, Call tm r k) ∧ Advance tm r := by
  induction r with
  | zero =>
    have z : Reset tm 0 := firstI h
    have o := climb h z (firstOne h)
    exact ⟨z,o,send h z o⟩
  | succ r ih =>
    have link : ∀ q R, Run tm (I r q (4::R)) (X (r+1) (carry r q (b r)) 0 R) :=
      fun q R => (ih.1 q (4::R)).trans (ih.2.2 (b r) q R)
    have z : Reset tm (r+1) := by
      intro q R
      exact (prevI h r q R).trans ((link 1 (rep q 3 R)).trans (jumps h (r+1) (b (r+1)) q R))
    have zc : Call tm (r+1) 0 := by
      intro a R
      exact (prevCol h h.D1 r a R).trans
        ((reflect3 h r (a+2) R).trans (link (a+2) R))
    have o := climb h z zc
    exact ⟨z,o,send h z o⟩

theorem dropFour (r a k : Nat) (R : Word) :
    Run tm (X r a (k+1) (4::R)) (X r (W r (k+1) a) k (4::R)) :=
  lower h (rows h r).1 ((rows h r).2.1 k) h.D4 a R

end BB.Pairs
namespace BB.Pairs
open Compressed66
def tier : Nat → Nat
  | 0 => 1
  | r+1 => carry r 1 (tier r)

def M := carry 4 6 (tier 4)
def last (m : Nat) : Config := ⟨none,1::2::2::rep m 3 (tag 5),3,[]⟩
theorem lastScore (m : Nat) : score (last m) = m + 9 := by
  simp [score,last,tag,cons0,count,countRep (by decide : 3 ≠ 0)]
  omega

theorem nextTier {tm : TM} (h : Core tm) (r : Nat) (R : Word) :
    Run tm (X r (tier r) 1 (4::3::R)) (X (r+1) (tier (r+1)) 1 R) :=
  ((rows h r).2.2 (tier r) 1 (3::R)).trans (jump h (r+1) (tier (r+1)) 0 R)

theorem finalJump (m : Nat) : Run machine (X 5 m 1 [2,3]) (last m) := ⟨1,rfl⟩

def tail4 : Word := rep 6 3 [4,3,2,3]
theorem middle : Run machine (X 0 1 1 code) (X 4 (tier 4) 6 [4,3,2,3]) :=
  (nextTier core 0 (4::3::4::3::4::tail4)).trans
   ((nextTier core 1 (4::3::4::tail4)).trans
   ((nextTier core 2 (4::tail4)).trans
   (((rows core 3).2.2 (tier 3) 1 tail4).trans (jumps core 4 (tier 4) 6 [4,3,2,3]))))

theorem exactHalt : Run machine initConfig (last M) :=
  Run.trans ⟨328,entry⟩ (middle.trans
    (((rows core 4).2.2 (tier 4) 6 [3,2,3]).trans
    ((jump core 5 M 0 [2,3]).trans (finalJump M))))

theorem complete : ValidTM 5 5 machine ∧ ∃ t, Reaches machine initConfig (last M) t ∧
    HaltsIn machine initConfig t ∧ score (last M) = M + 9 ∧ M + 9 ≤ t := by
  obtain ⟨t,ht⟩ := exactHalt
  exact ⟨valid,t,ht,⟨last M,ht,rfl⟩,lastScore M,
    Nat.le_trans (Nat.le_of_eq (lastScore M).symm) (blankScoreLeTime ht)⟩

end BB.Pairs
namespace BB.Pairs

theorem gainIter {f : Nat → Nat} (h : ∀ x, x+2 ≤ f x) (n z : Nat) :
    z+2*n ≤ iter f n z := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.le_trans (show z+2*(n+1) ≤ iter f n z+2 by omega) (h _)

theorem seedIter {f : Nat → Nat} (h : ∀ x, x+2 ≤ f x) (z n : Nat) :
    f z + 2*n ≤ iter f (n+1) z := by
  rw [iter_add]
  exact gainIter h n (f z)

theorem twiceIter {f g : Nat → Nat} (hg : FGHProps g)
    (h : ∀ x u, 1 ≤ u → 2*u ≤ x → 2*g u ≤ f x)
    (n x u : Nat) (hu : 1 ≤ u) (hxu : 2*u ≤ x) :
    2*iter g n u ≤ iter f n x := by
  induction n with
  | zero => exact hxu
  | succ n ih =>
    exact h _ _ (Nat.le_trans hu (iter_ge_self _ hg.ge_self n u)) ih

structure Strong (r k : Nat) : Prop where
  gain : ∀ a, a+2 ≤ W r k a
  seed : b r + 2*(k+1) ≤ W r k (b r)
  twice : ∀ a u, 1 ≤ u → 2*u ≤ a → 2*fOmegaMul r k u ≤ W r k a

theorem strengthCol {r k} (hb : 1 ≤ b r) (s : Strong r k) : Strong r (k+1) where
  gain a := by
    rw [nextCol]
    have t := gainIter s.gain (a+1) (b r)
    omega
  seed := by
    rw [nextCol]
    have t := seedIter s.gain (b r) (b r)
    have g := s.seed
    omega
  twice a u hu ha := by
    have start : 2*u ≤ iter (W r k) u (b r) := by
      have t := gainIter s.gain u (b r)
      omega
    have t := twiceIter (fOmegaMul_props r k) s.twice u _ u hu start
    rw [← iter_add] at t
    exact Nat.le_trans t (iter_mono_steps _ (fun x => Nat.le_trans (Nat.le_add_right x 2)
      (s.gain x)) (show u+u ≤ a+1 by omega) (b r))

theorem strengthLine {r} (hb : 1 ≤ b r) (s : Strong r 0) (k : Nat) : Strong r k := by
  induction k with
  | zero => exact s
  | succ k ih => exact strengthCol hb ih

theorem downGain {r} (s : ∀ k, Strong r k) (k a : Nat) : a+2*k ≤ G r k a := by
  induction k generalizing a with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [nextDown]
    have t := ih (W r (k+1) a)
    have m := (s (k+1)).gain a
    omega

theorem deltaPos (r : Nat) : 1 ≤ delta r := by cases r <;> simp [delta]

theorem nextGain {r} (s : ∀ k, Strong r k) (a : Nat) : a+2 ≤ W (r+1) 0 a := by
  rw [nextBase,carry]
  have t := downGain s (a+2) (b r)
  omega

theorem idxMono (r i j x : Nat) (h : i ≤ j) (hx : 1 ≤ x) :
    fOmegaMul r i x ≤ fOmegaMul r j x :=
  fPlus_mono_idx (fOmegaStep_props fZero_props r) h x hx

theorem strengthRow {r} (s : ∀ k, Strong r k) : Strong (r+1) 0 where
  gain := nextGain s
  seed := nextGain s (b (r+1))
  twice a u hu ha := by
    have bnd := (s (a+2)).seed
    have c := (s (a+1)).twice (W r (a+2) (b r)) u hu (by omega)
    have d := downGain s a (W r (a+1) (W r (a+2) (b r)))
    have g : fOmegaMul (r+1) 0 u ≤ fOmegaMul r (a+1) u :=
      idxMono r u (a+1) u (by omega) hu
    change 2*fOmegaMul (r+1) 0 u ≤ G r a (W r (a+1) (W r (a+2) (b r))) + delta r
    omega

theorem strength (r : Nat) : 1 ≤ b r ∧ ∀ k, Strong r k := by
  induction r with
  | zero =>
    have hz : 1 ≤ b 0 := by exact Nat.le_refl _
    refine ⟨hz,strengthLine hz ⟨fun _ => Nat.le_refl _,Nat.le_refl _,?_⟩⟩
    intro a u _ ha
    change 2*(u+1) ≤ a+2
    omega
  | succ r ih =>
    have hb : 1 ≤ b (r+1) := by
      rw [nextSeed,carry]
      have t := deltaPos r
      omega
    exact ⟨hb,strengthLine hb (strengthRow ih.2)⟩

theorem tierGain (r : Nat) : 1+3*r ≤ tier r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [tier,carry]
    have t := downGain (strength r).2 1 (tier r)
    have m := deltaPos r
    omega
theorem exitBound (r k a u : Nat) (hu : 1 ≤ u) (ha : 2*u ≤ a) :
    2*fOmegaMul r (k+1) u < carry r (k+1) a := by
  have s := (strength r).2
  have t := (s (k+1)).twice a u hu ha
  have g := downGain s k (W r (k+1) a)
  have p := deltaPos r
  rw [carry,nextDown]
  omega

theorem iterStrict {f} (p : FGHProps f) {x i j : Nat} (hx : 1 ≤ x) (h : i < j) :
    iter f i x < iter f j x := by
  have base := p.gt_pos _ (Nat.le_trans hx (iter_ge_self f p.ge_self i x))
  exact Nat.le_trans base (iter_mono_steps f p.ge_self (show i+1 ≤ j from h) x)

theorem idxStrict (r k : Nat) {x : Nat} (hx : 2 ≤ x) :
    fOmegaMul r k x < fOmegaMul r (k+1) x :=
  iterStrict (fOmegaMul_props r k) (show 1 ≤ x by omega) (show 1 < x from hx)

theorem leap (r : Nat) : fOmegaMul r 1 4 < fOmegaMul (r+1) 0 4 := by
  change fOmegaMul r 1 4 < fOmegaMul r 4 4
  have t : fOmegaMul r 1 4 < fOmegaMul r 2 4 := idxStrict r 1 (x:=4) (by decide)
  exact Nat.lt_of_lt_of_le t (idxMono r 2 4 4 (by decide) (by decide))

theorem fixedExit (r k a u : Nat) (hk : 1 ≤ k) (hu : 1 ≤ u) (ha : 2*u ≤ a) :
    2*fOmegaMul r k u < carry r k a := by
  cases k with
  | zero => cases hk
  | succ k => exact exitBound r k a u hu ha

theorem strictOld :
    iter (fOmegaMul 3 0) 2 4 < fOmegaMul 3 1 4 ∧ fOmegaMul 3 1 4 < fOmegaMul 4 0 4 :=
  ⟨iterStrict (fOmegaMul_props 3 0) (x:=4) (by decide) (show 2 < 4 by decide),
   leap 3⟩

theorem tight : 2*fOmegaMul 4 6 6 < M :=
  fixedExit 4 6 (tier 4) 6 (by decide) (by decide) (Nat.le_trans (show 2*6 ≤ 1+3*4 by decide) (tierGain 4))

theorem threshold : fOmegaMul 4 0 4 < M := by
  have a := idxMono 4 0 6 4 (by decide) (by decide)
  have b' := (fOmegaMul_props 4 6).mono 4 6 (by decide)
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans a b')
    (show fOmegaMul 4 6 6 ≤ 2*fOmegaMul 4 6 6 from Nat.le_mul_of_pos_left _ (by decide))) tight

open Compressed66
theorem accepted : ValidTM 5 5 machine ∧ ∃ t, Reaches machine initConfig (last M) t ∧
    HaltsIn machine initConfig t ∧ score (last M) = M + 9 ∧ score (last M) ≤ t ∧
    iter (fOmegaMul 3 0) 2 4 < fOmegaMul 3 1 4 ∧ fOmegaMul 3 1 4 < fOmegaMul 4 0 4 ∧
    fOmegaMul 4 0 4 < M ∧ 2*fOmegaMul 4 6 6 < M := by
  obtain ⟨v,t,ht,stop,sc,_⟩ := complete
  exact ⟨v,t,ht,stop,sc,blankScoreLeTime ht,strictOld.1,strictOld.2,threshold,tight⟩

end BB.Pairs
#print axioms BB.Pairs.accepted
