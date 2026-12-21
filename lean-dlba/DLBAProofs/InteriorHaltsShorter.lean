import DLBAParity.Lemmas
import DLBAParity.Targets
import DLBAProofs.SweepLadder

/-!
# DP-017 `InteriorHaltsShorter`: champions never halt in the interior

Proof for every `n`:
* `DP017.interior_halt_bound` ("Theorem C"): a run halting on a work cell takes at most `n*n*2^n + n - 1` steps
  (crossing count of each cut of the tape, by the result signature of the entry used, plus the alternation of the crossings).
* odd `n`: the odd sweep ladder `oddLadder` of `DLBAProofs.SweepLadder` (opfromthestart, PR #83) halts after `(n^2+1)*2^n + n - 2` steps;
  `n = 2`, `n = 4`: `champion2`, `champion4`.
* even `n >= 4`: the family `evenFam k` (`2k+4` states: the 4-state champion with `k` passive sweep pairs spliced into the entry
  of state B on the left marker) halts after `((2k+4)L + 2k) 2^L + 2L + 3` steps on `L` blank cells for all `k`, `L`, i.e. after
  `(n^2+n-4) 2^n + 2n + 3 > n^2 2^n + n` steps on the busy beaver start.
Written by Claude (Anthropic) agents for a user, see the pull request.
-/

/-!
# DP-017 groundwork: interior halts are short ("Theorem C")

In the OpenBeaver DLBA model (`DLBAParity/Machine.lean`), an `n`-state machine started
from `bbStart n h` that halts with the head on a work cell (`HaltsAtCell … t p`,
`1 ≤ p ≤ n`) halts within `n² 2ⁿ + n - 1` steps (`DP017.interior_halt_bound`).

General form (`DP017.interior_halt_bound_gen`): `q` states, `L ≥ 1` work cells, any start
with the head on cell 1; with `A`, `B` the numbers of right- and left-moving work entries,
`A + B + 1 ≤ 2q` and `t ≤ 2B·u + (L-1)(2·min(A,B)·u + 1) + 2A·u`, `u = 2^(L-1)`.

Proof. A halting run never repeats a configuration. Crossings of the edge `(j, j+1)`
from a work cell are configurations determined by their work entry and their tape with
the head cell erased, so there are at most `A·u` right crossings from work cell `j` and
`B·u` left crossings from work cell `j+1` (`count_bound`). Crossings of one edge
alternate (`alternation`), every step crosses one edge (`total`), and the halting entry
is neither right- nor left-moving (`A + B ≤ 2q - 1`).
-/
namespace DP017

/-- Number of `i < t` with `f i`. -/
def cnt (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => cnt f t + (if f t then 1 else 0)

theorem cnt_le (f : Nat → Bool) : ∀ t, cnt f t ≤ t := by
  intro t; induction t with
  | zero => simp [cnt]
  | succ t ih => simp only [cnt]; split <;> omega

theorem cnt_mono (f : Nat → Bool) (a : Nat) : ∀ b, a ≤ b → cnt f a ≤ cnt f b := by
  intro b hab
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with h | h
    · subst h; exact Nat.le_refl _
    · have := ih (by omega); simp only [cnt]; split <;> omega

theorem cnt_lt_of (f : Nat → Bool) (k b : Nat) (hk : k < b) (hf : f k = true) :
    cnt f k < cnt f b := by
  have h1 := cnt_mono f (k + 1) b hk
  simp [cnt, hf] at h1
  omega

theorem cnt_le_pred (f : Nat → Bool) (k m : Nat) (hk : k < m) (hf : f k = false) :
    cnt f m + 1 ≤ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [cnt]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with h | h
    · subst h; simp [hf]; exact cnt_le f k
    · have := ih h; split <;> omega

theorem cnt_or (f g : Nat → Bool) (hd : ∀ k, ¬ (f k = true ∧ g k = true)) :
    ∀ m, cnt f m + cnt g m = cnt (fun k => f k || g k) m := by
  intro m; induction m with
  | zero => simp [cnt]
  | succ m ih =>
    simp only [cnt]
    have := hd m
    rw [← ih]
    revert this
    simp only [Bool.or_eq_true]
    repeat' split
    all_goals (intro; simp_all <;> omega)

/-- Pigeonhole: an injection of the counted times into `[0, N)`. -/
theorem cnt_pigeon (f : Nat → Bool) (g : Nat → Nat) : ∀ t N,
    (∀ i, i < t → f i = true → g i < N) →
    (∀ i j, i < t → j < t → f i = true → f j = true → g i = g j → i = j) →
    cnt f t ≤ N := by
  intro t
  induction t generalizing g with
  | zero => intro N _ _; simp [cnt]
  | succ t ih =>
    intro N hlt hinj
    simp only [cnt]
    cases hft : f t
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      exact ih g N (fun i hi hf => hlt i (by omega) hf)
        (fun i j hi hj => hinj i j (by omega) (by omega))
    · simp only [ite_true]
      have hv := hlt t (by omega) hft
      have hne : ∀ i, i < t → f i = true → g i ≠ g t := by
        intro i hi hf he
        have := hinj i t (by omega) (by omega) hf hft he
        omega
      have := ih (fun i => if g i < g t then g i else g i - 1) (N - 1) ?_ ?_
      · omega
      · intro i hi hf
        have h1 := hlt i (by omega) hf
        have h2 := hne i hi hf
        split <;> omega
      · intro i j hi hj hfi hfj he
        have h1 := hne i hi hfi
        have h2 := hne j hj hfj
        apply hinj i j (by omega) (by omega) hfi hfj
        split at he <;> split at he <;> omega

/-- Finite sum `Σ_{j<m} e j`. -/
def sumTo (e : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumTo e m + e m

theorem sumTo_add (e f : Nat → Nat) : ∀ m, sumTo (fun j => e j + f j) m = sumTo e m + sumTo f m := by
  intro m; induction m with
  | zero => simp [sumTo]
  | succ m ih => simp only [sumTo, ih]; omega

theorem sumTo_ind (k : Nat) : ∀ m, sumTo (fun j => if j = k then 1 else 0) m = if k < m then 1 else 0 := by
  intro m; induction m with
  | zero => simp [sumTo]
  | succ m ih =>
    simp only [sumTo, ih]
    by_cases h1 : k < m
    · have : m ≠ k := by omega
      simp [h1, this]; omega
    · by_cases h2 : m = k
      · subst h2; simp
      · have : ¬ k < m + 1 := by omega
        simp [h1, h2, this]

theorem sumTo_ext (e f : Nat → Nat) : ∀ m, (∀ j, j < m → e j = f j) → sumTo e m = sumTo f m := by
  intro m; induction m with
  | zero => intro _; rfl
  | succ m ih => intro h; simp only [sumTo]; rw [ih (fun j hj => h j (by omega)), h m (by omega)]

/-- Head-walk facts: `h` moves by exactly one cell per step. -/
def Walk (h : Nat → Nat) (t : Nat) : Prop := ∀ i, i < t → h (i + 1) = h i + 1 ∨ h i = h (i + 1) + 1

def rgt (h : Nat → Nat) (j : Nat) : Nat → Bool := fun i => decide (h i = j ∧ h (i + 1) = j + 1)
def lft (h : Nat → Nat) (j : Nat) : Nat → Bool := fun i => decide (h i = j + 1 ∧ h (i + 1) = j)

/-- Crossings of edge `(j, j+1)` alternate. -/
theorem alternation (h : Nat → Nat) (j : Nat) : ∀ t, Walk h t →
    cnt (rgt h j) t + (if j < h 0 then 1 else 0) = cnt (lft h j) t + (if j < h t then 1 else 0) := by
  intro t; induction t with
  | zero => intro _; simp [cnt]
  | succ t ih =>
    intro hw
    have ih' := ih (fun i hi => hw i (by omega))
    have hs := hw t (by omega)
    simp only [cnt, rgt, lft, decide_eq_true_eq] at ih' ⊢
    revert ih' hs
    repeat' split
    all_goals omega

/-- Every step crosses exactly one edge, so `t` is the sum of the crossings. -/
theorem total (h : Nat → Nat) (L : Nat) : ∀ t, Walk h t → (∀ i, i ≤ t → h i ≤ L + 1) →
    sumTo (fun j => cnt (rgt h j) t + cnt (lft h j) t) (L + 1) = t := by
  intro t; induction t with
  | zero =>
    intro _ _
    have z : ∀ m, sumTo (fun j => cnt (rgt h j) 0 + cnt (lft h j) 0) m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp only [sumTo, ih]; rfl
    exact z _
  | succ t ih =>
    intro hw hb
    have ih' := ih (fun i hi => hw i (by omega)) (fun i hi => hb i (by omega))
    have hs := hw t (by omega)
    let k := min (h t) (h (t + 1))
    have hk : k < L + 1 := by have := hb (t+1) (by omega); have := hb t (by omega); omega
    have e : ∀ j, j < L + 1 → cnt (rgt h j) (t+1) + cnt (lft h j) (t+1) =
        (cnt (rgt h j) t + cnt (lft h j) t) + (if j = k then 1 else 0) := by
      intro j _
      simp only [cnt, rgt, lft, k, decide_eq_true_eq]
      revert hs
      repeat' split
      all_goals omega
    rw [sumTo_ext _ _ _ e, sumTo_add, ih', sumTo_ind]
    simp [hk]

/-- Summing bounded crossings: ends `e 0`, `e L`, inner edges at most `K`. -/
theorem sum_split (e : Nat → Nat) (L K : Nat) (hL : 1 ≤ L) (hin : ∀ j, 1 ≤ j → j < L → e j ≤ K) :
    sumTo e (L + 1) ≤ e 0 + (L - 1) * K + e L := by
  have key : ∀ m, m + 1 ≤ L → sumTo e (m + 1) ≤ e 0 + m * K := by
    intro m; induction m with
    | zero => intro _; simp [sumTo]
    | succ m ih =>
      intro hm
      have := ih (by omega)
      have := hin (m + 1) (by omega) (by omega)
      show sumTo e (m + 1) + e (m + 1) ≤ e 0 + (m + 1) * K
      rw [Nat.add_mul]; omega
  have := key (L - 1) (by omega)
  show sumTo e L + e L ≤ _
  have hL' : L - 1 + 1 = L := by omega
  rw [hL'] at this
  omega

end DP017
namespace DP017
open DLBAParity

/-- Work entry `(s, b)` writes a work symbol and moves right. -/
def isRe {q : Nat} (M : Machine q) (s : Fin q) (b : Fin 2) : Bool :=
  match M.δ s (.work b) with
  | some (_, .work _, .R) => true
  | _ => false

/-- Work entry `(s, b)` writes a work symbol and moves left. -/
def isLe {q : Nat} (M : Machine q) (s : Fin q) (b : Fin 2) : Bool :=
  match M.δ s (.work b) with
  | some (_, .work _, .L) => true
  | _ => false

/-- Entries indexed by `k = 2 s + b`. -/
def entR {q : Nat} (M : Machine q) (k : Nat) : Bool :=
  if h : k / 2 < q then isRe M ⟨k / 2, h⟩ ⟨k % 2, Nat.mod_lt _ (by decide)⟩ else false
def entL {q : Nat} (M : Machine q) (k : Nat) : Bool :=
  if h : k / 2 < q then isLe M ⟨k / 2, h⟩ ⟨k % 2, Nat.mod_lt _ (by decide)⟩ else false

theorem entR_eq {q : Nat} (M : Machine q) (s : Fin q) (b : Fin 2) :
    entR M (2 * s.val + b.val) = isRe M s b := by
  have := b.isLt; have := s.isLt
  unfold entR
  split
  · congr 1 <;> apply Fin.ext <;> simp only <;> omega
  · omega

theorem entL_eq {q : Nat} (M : Machine q) (s : Fin q) (b : Fin 2) :
    entL M (2 * s.val + b.val) = isLe M s b := by
  have := b.isLt; have := s.isLt
  unfold entL
  split
  · congr 1 <;> apply Fin.ext <;> simp only <;> omega
  · omega

theorem isRe_isLe {q : Nat} (M : Machine q) (s : Fin q) (b : Fin 2) :
    ¬ (isRe M s b = true ∧ isLe M s b = true) := by
  unfold isRe isLe
  split <;> split <;> simp_all

theorem entR_entL {q : Nat} (M : Machine q) (k : Nat) : ¬ (entR M k = true ∧ entL M k = true) := by
  unfold entR entL
  split
  · exact isRe_isLe M _ _
  · simp

theorem read_work {q : Nat} (c : Config q) (b : Fin 2) (hp : c.head ≠ 0)
    (hb : c.tape[c.head - 1]? = some b) : DLBAParity.read c = .work b := by
  unfold DLBAParity.read; simp [hp, hb]

theorem step_R_entry {q : Nat} (M : Machine q) (c d : Config q) (b : Fin 2) (hp : c.head ≠ 0)
    (hb : c.tape[c.head - 1]? = some b) (hs : step M c = some d) (hd : d.head = c.head + 1) :
    isRe M c.state b = true := by
  unfold step at hs
  rw [read_work c b hp hb] at hs
  unfold isRe
  rcases hδ : M.δ c.state (.work b) with _ | ⟨q', s, dir⟩
  · simp [hδ] at hs
  · rw [hδ] at hs
    cases s <;> cases dir <;> simp [hp] at hs ⊢ <;> (try (subst hs; revert hd; simp; try omega))

theorem step_L_entry {q : Nat} (M : Machine q) (c d : Config q) (b : Fin 2) (hp : c.head ≠ 0)
    (hb : c.tape[c.head - 1]? = some b) (hs : step M c = some d) (hd : d.head + 1 = c.head) :
    isLe M c.state b = true := by
  unfold step at hs
  rw [read_work c b hp hb] at hs
  unfold isLe
  rcases hδ : M.δ c.state (.work b) with _ | ⟨q', s, dir⟩
  · simp [hδ] at hs
  · rw [hδ] at hs
    cases s <;> cases dir <;> simp [hp] at hs ⊢
    obtain ⟨_, hs⟩ := hs
    subst hs; simp at hd; omega

theorem step_moves {q : Nat} (M : Machine q) (c d : Config q) (hs : step M c = some d) :
    d.head = c.head + 1 ∨ c.head = d.head + 1 := by
  unfold step at hs
  rcases hδ : M.δ c.state (DLBAParity.read c) with _ | ⟨q', s, dir⟩
  · simp [hδ] at hs
  · simp only [hδ] at hs
    split at hs
    · simp at hs
    all_goals
      split at hs <;> (try split at hs) <;> simp at hs <;> (try subst hs) <;> simp <;> omega

theorem halt_not_R {q : Nat} (M : Machine q) (c : Config q) (b : Fin 2) (hp : c.head ≠ 0)
    (hl : c.head ≤ c.tape.length) (hb : c.tape[c.head - 1]? = some b)
    (hr : isRe M c.state b = true) : step M c ≠ none := by
  unfold isRe at hr
  unfold step
  rw [read_work c b hp hb]
  split at hr <;> simp_all

theorem halt_not_L {q : Nat} (M : Machine q) (c : Config q) (b : Fin 2) (hp : c.head ≠ 0)
    (hb : c.tape[c.head - 1]? = some b)
    (hr : isLe M c.state b = true) : step M c ≠ none := by
  unfold isLe at hr
  unfold step
  rw [read_work c b hp hb]
  split at hr <;> simp_all

end DP017
namespace DP017
open DLBAParity

/-! ## Tapes as numbers (after DP-001 `HaltBound`) -/

/-- A work tape read as a binary number. -/
def tapeNat : List (Fin 2) → Nat
  | [] => 0
  | a :: l => a.val + 2 * tapeNat l

theorem tapeNat_lt : ∀ l : List (Fin 2), tapeNat l < 2 ^ l.length := by
  intro l
  induction l with
  | nil => simp [tapeNat]
  | cons a l ih =>
    simp only [tapeNat, List.length_cons, Nat.pow_succ]
    have := a.isLt
    omega

theorem tapeNat_inj : ∀ l l' : List (Fin 2), l.length = l'.length →
    tapeNat l = tapeNat l' → l = l' := by
  intro l
  induction l with
  | nil =>
    intro l' hl _
    cases l' with
    | nil => rfl
    | cons b l' => simp at hl
  | cons a l ih =>
    intro l' hl h
    cases l' with
    | nil => simp at hl
    | cons b l' =>
      simp only [tapeNat] at h
      have ha := a.isLt
      have hb := b.isLt
      have h1 : a.val = b.val := by omega
      have h2 : tapeNat l = tapeNat l' := by omega
      have h3 : a = b := Fin.ext h1
      have h4 : l = l' := ih l' (by simpa using hl) h2
      rw [h3, h4]

/-- Mixed-radix digits are unique. -/
theorem mul_add_inj {P A A' x x' : Nat} (hx : x < P) (hx' : x' < P)
    (h : A * P + x = A' * P + x') : A = A' ∧ x = x' := by
  have hA : A = A' := by
    rcases Nat.lt_trichotomy A A' with hlt | heq | hgt
    · exfalso
      have h1 : (A + 1) * P ≤ A' * P := Nat.mul_le_mul_right P hlt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · exact heq
    · exfalso
      have h1 : (A' + 1) * P ≤ A * P := Nat.mul_le_mul_right P hgt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
  subst hA
  exact ⟨rfl, by omega⟩

theorem mul_add_lt {P A r x : Nat} (hr : r < A) (hx : x < P) : r * P + x < A * P := by
  have h1 : (r + 1) * P ≤ A * P := Nat.mul_le_mul_right P hr
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Two tapes of the same length that agree at cell `k` and agree once cell `k` is
erased are equal. -/
theorem eraseIdx_inj {α : Type} (l l' : List α) (k : Nat) (hk : k < l.length)
    (hlen : l.length = l'.length) (hkk : l[k]? = l'[k]?) (he : l.eraseIdx k = l'.eraseIdx k) :
    l = l' := by
  rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ] at he
  obtain ⟨h1, h2⟩ := List.append_inj he (by simp; omega)
  apply List.ext_getElem?
  intro n
  rcases Nat.lt_trichotomy n k with h | h | h
  · have a := congrArg (fun l => l[n]?) h1
    simp only [List.getElem?_take, h, ite_true] at a
    exact a
  · subst h; exact hkk
  · have a := congrArg (fun l => l[n - (k + 1)]?) h2
    simp only [List.getElem?_drop] at a
    have e : k + 1 + (n - (k + 1)) = n := by omega
    rw [e] at a
    exact a

theorem exists_get {α : Type} (l : List α) (k : Nat) (hk : k < l.length) : ∃ b, l[k]? = some b :=
  ⟨l[k], List.getElem?_eq_getElem hk⟩

/-- The counting core. Times `i < t` counted by `S` all have the head on work cell `p`
and use a work entry of kind `E`; the configurations are pairwise different and have
`L` work cells. Then there are at most `#E · 2^(L-1)` such times: the configuration is
determined by its entry and its tape with cell `p` erased. -/
theorem count_bound {q : Nat} (cfg : Nat → Config q) (t L p : Nat)
    (E : Fin q → Fin 2 → Bool) (Ek : Nat → Bool)
    (hEk : ∀ (s : Fin q) (b : Fin 2), Ek (2 * s.val + b.val) = E s b)
    (hlen : ∀ i, i < t → (cfg i).tape.length = L)
    (hinj : ∀ i j, i < j → j < t → cfg i ≠ cfg j)
    (hp1 : 1 ≤ p) (hpL : p ≤ L) (S : Nat → Bool)
    (hS : ∀ i, i < t → S i = true → (cfg i).head = p ∧
      ∃ b, (cfg i).tape[p - 1]? = some b ∧ E (cfg i).state b = true) :
    cnt S t ≤ cnt Ek (2 * q) * 2 ^ (L - 1) := by
  let bOf : Nat → Fin 2 := fun i => ((cfg i).tape[p - 1]?).getD 0
  let kOf : Nat → Nat := fun i => 2 * (cfg i).state.val + (bOf i).val
  let g : Nat → Nat := fun i =>
    cnt Ek (kOf i) * 2 ^ (L - 1) + tapeNat ((cfg i).tape.eraseIdx (p - 1))
  have hb : ∀ i, i < t → S i = true → (cfg i).head = p ∧
      (cfg i).tape[p - 1]? = some (bOf i) ∧ Ek (kOf i) = true := by
    intro i hi hs
    obtain ⟨hh, b, hb, he⟩ := hS i hi hs
    refine ⟨hh, ?_, ?_⟩
    · simp only [bOf, hb, Option.getD_some]
    · have : bOf i = b := by simp only [bOf, hb, Option.getD_some]
      simp only [kOf, hEk, this, he]
  have hkq : ∀ i, kOf i < 2 * q := by
    intro i
    have := (cfg i).state.isLt
    have := (bOf i).isLt
    simp only [kOf]; omega
  have htn : ∀ i, i < t → tapeNat ((cfg i).tape.eraseIdx (p - 1)) < 2 ^ (L - 1) := by
    intro i hi
    have := tapeNat_lt ((cfg i).tape.eraseIdx (p - 1))
    rw [List.length_eraseIdx, hlen i hi] at this
    simp only [show p - 1 < L by omega, ite_true] at this
    exact this
  apply cnt_pigeon S g t
  · intro i hi hs
    obtain ⟨_, _, he⟩ := hb i hi hs
    exact mul_add_lt (cnt_lt_of Ek _ _ (hkq i) he) (htn i hi)
  · intro i j hi hj hsi hsj hg
    obtain ⟨hhi, hbi, hei⟩ := hb i hi hsi
    obtain ⟨hhj, hbj, hej⟩ := hb j hj hsj
    obtain ⟨hr, ht⟩ := mul_add_inj (htn i hi) (htn j hj) hg
    have hk : kOf i = kOf j := by
      rcases Nat.lt_trichotomy (kOf i) (kOf j) with h | h | h
      · have := cnt_lt_of Ek _ _ h hei; omega
      · exact h
      · have := cnt_lt_of Ek _ _ h hej; omega
    have hbv : (bOf i).val = (bOf j).val := by
      have := (bOf i).isLt; have := (bOf j).isLt; simp only [kOf] at hk; omega
    have hsv : (cfg i).state.val = (cfg j).state.val := by
      have := (bOf i).isLt; have := (bOf j).isLt; simp only [kOf] at hk; omega
    have hbe : bOf i = bOf j := Fin.ext hbv
    have hlen' : ((cfg i).tape.eraseIdx (p - 1)).length = ((cfg j).tape.eraseIdx (p - 1)).length := by
      simp only [List.length_eraseIdx, hlen i hi, hlen j hj]
    have hte := tapeNat_inj _ _ hlen' ht
    have htape : (cfg i).tape = (cfg j).tape :=
      eraseIdx_inj _ _ (p - 1) (by rw [hlen i hi]; omega) (by rw [hlen i hi, hlen j hj])
        (by rw [hbi, hbj, hbe]) hte
    have hc : cfg i = cfg j := by
      have e1 : cfg i = ⟨(cfg i).state, (cfg i).head, (cfg i).tape⟩ := rfl
      have e2 : cfg j = ⟨(cfg j).state, (cfg j).head, (cfg j).tape⟩ := rfl
      rw [e1, e2, Fin.ext hsv, hhi, hhj, htape]
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd hc (hinj i j h hj)
    · exact h
    · exact absurd hc.symm (hinj j i h hi)

end DP017
namespace DP017
open DLBAParity

theorem step_valid {q : Nat} (M : Machine q) (L : Nat) (c d : Config q)
    (hv : c.tape.length = L ∧ c.head ≤ L + 1) (h : step M c = some d) :
    d.tape.length = L ∧ d.head ≤ L + 1 := by
  obtain ⟨hlen, hhd⟩ := hv
  unfold step at h
  rcases hδ : M.δ c.state (DLBAParity.read c) with _ | ⟨q', s, dir⟩
  · simp [hδ] at h
  · simp only [hδ] at h
    split at h
    all_goals (try (simp at h; done))
    all_goals
      rename_i _ _ t ht
      have htl : t.length = c.tape.length := by
        split at ht <;> simp at ht <;> subst ht <;> simp
      split at h <;> simp at h <;> subst h <;> simp [htl, hlen] <;> omega

/-- The configurations of a run that halts at time `t`. -/
def cfgOf {q : Nat} (M : Machine q) (c0 : Config q) (i : Nat) : Config q :=
  (run M i c0).getD c0

/-- The general bound: `q` states, `L` work cells, any start with the head on cell 1,
halting with the head on a work cell. `A`, `B` = numbers of right- and left-moving work
entries. -/
theorem interior_halt_bound_gen {q : Nat} (M : Machine q) (c0 : Config q) (L : Nat)
    (hL : 1 ≤ L) (hlen0 : c0.tape.length = L) (hh0 : c0.head = 1) (t p : Nat)
    (hh : HaltsAtCell M c0 t p) (hp1 : 1 ≤ p) (hpL : p ≤ L) :
    cnt (entR M) (2 * q) + cnt (entL M) (2 * q) + 1 ≤ 2 * q ∧
    t ≤ 2 * cnt (entL M) (2 * q) * 2 ^ (L - 1) +
      (L - 1) * (2 * min (cnt (entR M) (2 * q)) (cnt (entL M) (2 * q)) * 2 ^ (L - 1) + 1) +
      2 * cnt (entR M) (2 * q) * 2 ^ (L - 1) := by
  obtain ⟨cf, hrun, hstop, hpos⟩ := hh
  let cfg := cfgOf M c0
  let A := cnt (entR M) (2 * q)
  let B := cnt (entL M) (2 * q)
  let u := 2 ^ (L - 1)
  -- the run
  have hpre : ∀ i, i ≤ t → run M i c0 = some (cfg i) := by
    intro i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [run_add] at hrun
    cases h : run M i c0 with
    | none => simp [h] at hrun
    | some c => simp [cfg, cfgOf, h]
  have hcf : cfg t = cf := by
    have := hpre t (Nat.le_refl _); rw [hrun] at this; exact (Option.some.inj this).symm
  have hstep : ∀ i, i < t → step M (cfg i) = some (cfg (i + 1)) := by
    intro i hi
    have h1 := hpre (i + 1) hi
    rw [run_add, hpre i (by omega)] at h1
    simp only [Option.bind_some, run] at h1
    cases hs : step M (cfg i) with
    | none => simp [hs] at h1
    | some d => simp [hs] at h1; rw [h1]
  have hvalid : ∀ i, i ≤ t → (cfg i).tape.length = L ∧ (cfg i).head ≤ L + 1 := by
    intro i
    induction i with
    | zero =>
      intro _
      have : cfg 0 = c0 := by simp [cfg, cfgOf, run]
      rw [this, hlen0, hh0]; omega
    | succ i ih =>
      intro hi
      exact step_valid M L _ _ (ih (by omega)) (hstep i (by omega))
  have hnorep : ∀ i j, i < j → j ≤ t → cfg i ≠ cfg j := by
    intro i j hij hjt hc
    obtain ⟨k0, hk0⟩ := Nat.exists_eq_add_of_le hjt
    have h1 : run M (i + k0) c0 = some cf := by
      have e1 : run M (i + k0) c0 = run M k0 (cfg i) := by
        rw [run_add, hpre i (by omega)]; rfl
      have e2 : run M (j + k0) c0 = run M k0 (cfg j) := by
        rw [run_add, hpre j hjt]; rfl
      rw [e1, hc, ← e2, ← hk0]
      exact hrun
    have := haltsAt_unique M c0 t (i + k0) ⟨cf, hrun, hstop⟩ ⟨cf, h1, hstop⟩
    omega
  -- head walk
  let hd : Nat → Nat := fun i => (cfg i).head
  have hwalk : Walk hd t := fun i hi => step_moves M _ _ (hstep i hi)
  have hd0 : hd 0 = 1 := by
    show (cfg 0).head = 1
    have : cfg 0 = c0 := by simp [cfg, cfgOf, run]
    rw [this, hh0]
  -- entry counts
  have hAB : A + B + 1 ≤ 2 * q := by
    have hv := hvalid t (Nat.le_refl _)
    rw [hcf] at hv
    obtain ⟨b, hb⟩ := exists_get cf.tape (p - 1) (by omega)
    have hp0 : cf.head ≠ 0 := by omega
    have hb' : cf.tape[cf.head - 1]? = some b := by rw [hpos]; exact hb
    have hR : entR M (2 * cf.state.val + b.val) = false := by
      rw [entR_eq]
      cases hr : isRe M cf.state b
      · rfl
      · exact absurd hstop (halt_not_R M cf b hp0 (by omega) hb' hr)
    have hLe : entL M (2 * cf.state.val + b.val) = false := by
      rw [entL_eq]
      cases hr : isLe M cf.state b
      · rfl
      · exact absurd hstop (halt_not_L M cf b hp0 hb' hr)
    have hor := cnt_or (entR M) (entL M) (entR_entL M) (2 * q)
    have := cnt_le_pred (fun k => entR M k || entL M k) (2 * cf.state.val + b.val) (2 * q)
      (by have := cf.state.isLt; have := b.isLt; omega) (by simp [hR, hLe])
    show cnt (entR M) (2 * q) + cnt (entL M) (2 * q) + 1 ≤ 2 * q
    omega
  have hlenT : ∀ i, i < t → (cfg i).tape.length = L := fun i hi => (hvalid i (by omega)).1
  have hinjT : ∀ i j, i < j → j < t → cfg i ≠ cfg j :=
    fun i j hij hj => hnorep i j hij (by omega)
  -- right crossings from work cell j
  have hx : ∀ j, 1 ≤ j → j ≤ L → cnt (rgt hd j) t ≤ A * u := by
    intro j hj1 hjL
    apply count_bound cfg t L j (isRe M) (entR M) (entR_eq M) hlenT hinjT hj1 hjL
    intro i hi hs
    simp only [rgt, hd, decide_eq_true_eq] at hs
    obtain ⟨hs1, hs2⟩ := hs
    refine ⟨hs1, ?_⟩
    obtain ⟨b, hb⟩ := exists_get (cfg i).tape (j - 1) (by rw [hlenT i hi]; omega)
    refine ⟨b, hb, ?_⟩
    exact step_R_entry M (cfg i) (cfg (i + 1)) b (by omega) (by rw [hs1]; exact hb)
      (hstep i hi) (by omega)
  -- left crossings from work cell j + 1
  have hy : ∀ j, j + 1 ≤ L → cnt (lft hd j) t ≤ B * u := by
    intro j hjL
    apply count_bound cfg t L (j + 1) (isLe M) (entL M) (entL_eq M) hlenT hinjT (by omega) hjL
    intro i hi hs
    simp only [lft, hd, decide_eq_true_eq] at hs
    obtain ⟨hs1, hs2⟩ := hs
    refine ⟨hs1, ?_⟩
    obtain ⟨b, hb⟩ := exists_get (cfg i).tape (j + 1 - 1) (by rw [hlenT i hi]; omega)
    refine ⟨b, hb, ?_⟩
    exact step_L_entry M (cfg i) (cfg (i + 1)) b (by omega) (by rw [hs1]; exact hb)
      (hstep i hi) (by omega)
  -- sum over edges
  have htot := total hd L t hwalk (fun i hi => (hvalid i hi).2)
  let e : Nat → Nat := fun j => cnt (rgt hd j) t + cnt (lft hd j) t
  have hsplit := sum_split e L (2 * min A B * u + 1) hL (by
    intro j hj1 hjL
    have halt := alternation hd j t hwalk
    simp only [hd0, show ¬ j < 1 by omega, ite_false] at halt
    have h1 := hx j hj1 (by omega)
    have h2 := hy j (by omega)
    show cnt (rgt hd j) t + cnt (lft hd j) t ≤ 2 * min A B * u + 1
    rcases Nat.le_total A B with hab | hab
    · rw [Nat.min_eq_left hab, Nat.mul_assoc]
      split at halt <;> omega
    · rw [Nat.min_eq_right hab, Nat.mul_assoc]
      split at halt <;> omega)
  have he0 : e 0 ≤ 2 * B * u := by
    have halt := alternation hd 0 t hwalk
    simp only [hd0, show 0 < 1 by omega, ite_true] at halt
    have h2 := hy 0 (by omega)
    show cnt (rgt hd 0) t + cnt (lft hd 0) t ≤ 2 * B * u
    rw [Nat.mul_assoc]
    split at halt <;> omega
  have heL : e L ≤ 2 * A * u := by
    have halt := alternation hd L t hwalk
    simp only [hd0, show ¬ L < 1 by omega, ite_false] at halt
    have h1 := hx L hL (Nat.le_refl _)
    show cnt (rgt hd L) t + cnt (lft hd L) t ≤ 2 * A * u
    rw [Nat.mul_assoc]
    split at halt <;> omega
  refine ⟨hAB, ?_⟩
  have : t = sumTo e (L + 1) := htot.symm
  show t ≤ 2 * B * u + (L - 1) * (2 * min A B * u + 1) + 2 * A * u
  omega

/-- DP-017 bound: a machine that halts with the head on a work cell, from the busy
beaver start, halts within `n² 2ⁿ + n - 1` steps. -/
theorem interior_halt_bound (n : Nat) (h : 0 < n) (M : Machine n) (t p : Nat)
    (hh : HaltsAtCell M (bbStart n h) t p) (h1 : 1 ≤ p) (h2 : p ≤ n) :
    t ≤ n * n * 2 ^ n + n - 1 := by
  obtain ⟨hAB, ht⟩ := interior_halt_bound_gen M (bbStart n h) n h (by simp [bbStart]) rfl t p hh h1 h2
  generalize cnt (entR M) (2 * n) = A at hAB ht
  generalize cnt (entL M) (2 * n) = B at hAB ht
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at ht ⊢
  generalize hu : 2 ^ m = u at ht
  have hpow : 2 ^ (m + 1) = 2 * u := by rw [Nat.pow_succ, hu, Nat.mul_comm]
  rw [hpow]
  have hmin : min A B ≤ m := by
    rcases Nat.le_total A B with hab | hab
    · rw [Nat.min_eq_left hab]; omega
    · rw [Nat.min_eq_right hab]; omega
  have k1 : (A + B) * u ≤ (2 * m + 1) * u := Nat.mul_le_mul_right _ (by omega)
  have k2 : m * (2 * min A B * u + 1) ≤ m * (2 * m * u + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ hmin)) _)
  have e1 : 2 * B * u + 2 * A * u = 2 * ((A + B) * u) := by grind
  have e2 : (m + 1) * (m + 1) * (2 * u) + m = 2 * ((2 * m + 1) * u) + m * (2 * m * u + 1) := by grind
  omega

end DP017


namespace DP017
open DLBAParity

/-- DP-017 for every odd n: an interior halt is beaten (n = 1 by champion1, n = 2k+1 >= 3 by oddLadder k). -/
theorem interior_shorter_odd (n : Nat) (h : 0 < n) (hodd : n % 2 = 1) (M : Machine n) (t p : Nat)
    (hh : HaltsAtCell M (bbStart n h) t p) (h1 : 1 ≤ p) (h2 : p ≤ n) :
    ∃ (M' : Machine n) (t' : Nat), HaltsAt M' (bbStart n h) t' ∧ t < t' := by
  have hb := interior_halt_bound n h M t p hh h1 h2
  obtain ⟨k, rfl⟩ : ∃ k, n = 2*k+1 := ⟨n/2, by omega⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨champion1, 3, champion1_halts, ?_⟩
    simp at hb; omega
  · refine ⟨DLBAParity.Solved.oddLadder k, ((2*k)*((2*k+1)+1) + 2) * 2^(2*k+1) + (2*k+1) - 2,
      DLBAParity.Solved.oddLadder_halts_L k (2*k+1) hk (by omega), ?_⟩
    have hp : 2 ≤ 2^(2*k+1) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ 2*k+1 by omega)
      simpa using this
    have e : (2*k)*((2*k+1)+1) + 2 = (2*k+1)*(2*k+1) + 1 := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    rw [e, Nat.add_mul, Nat.one_mul]
    omega

/-- DP-017 at n = 2 and n = 4 (published champions 19 > 17, 267 > 259). -/
theorem interior_shorter_2 (h : 0 < 2) (M : Machine 2) (t p : Nat)
    (hh : HaltsAtCell M (bbStart 2 h) t p) (h1 : 1 ≤ p) (h2 : p ≤ 2) :
    ∃ (M' : Machine 2) (t' : Nat), HaltsAt M' (bbStart 2 h) t' ∧ t < t' := by
  have hb := interior_halt_bound 2 h M t p hh h1 h2
  exact ⟨champion2, 19, champion2_halts, by simp at hb; omega⟩

theorem interior_shorter_4 (h : 0 < 4) (M : Machine 4) (t p : Nat)
    (hh : HaltsAtCell M (bbStart 4 h) t p) (h1 : 1 ≤ p) (h2 : p ≤ 4) :
    ∃ (M' : Machine 4) (t' : Nat), HaltsAt M' (bbStart 4 h) t' ∧ t < t' := by
  have hb := interior_halt_bound 4 h M t p hh h1 h2
  exact ⟨champion4, 267, champion4_halts, by simp at hb; omega⟩

end DP017



namespace DLBAParity.EvenFam
open DLBAParity

/-- The even family E_k: champion4 (states A,B,C,D = 0..3) with k passive sweep pairs
(states 4+2i right sweeper, 5+2i left sweeper) spliced into the left-marker entry of B. -/
def evenFam (k : Nat) : Machine (2*k+4) where
  δ := fun s cell =>
    if s.val = 0 then
      match cell with
      | .lend => none
      | .work a => if a.val = 0 then some (⟨0, by omega⟩, .work 0, .R) else some (⟨3, by omega⟩, .work 1, .L)
      | .rend => some (⟨1, by omega⟩, .rend, .L)
    else if s.val = 1 then
      match cell with
      | .lend => if hk : k = 0 then some (⟨2, by omega⟩, .lend, .R) else some (⟨4, by omega⟩, .lend, .R)
      | .work a => if a.val = 0 then some (⟨0, by omega⟩, .work 1, .R) else some (⟨1, by omega⟩, .work 0, .L)
      | .rend => none
    else if s.val = 2 then
      match cell with
      | .lend => none
      | .work a => if a.val = 0 then some (⟨1, by omega⟩, .work 1, .L) else some (⟨2, by omega⟩, .work 1, .R)
      | .rend => some (⟨3, by omega⟩, .rend, .L)
    else if s.val = 3 then
      match cell with
      | .lend => none
      | .work a => if a.val = 0 then some (⟨3, by omega⟩, .work 0, .L) else some (⟨2, by omega⟩, .work 0, .R)
      | .rend => none
    else if hp : s.val % 2 = 0 then
      match cell with
      | .work a => some (s, .work a, .R)
      | .rend => some (⟨s.val + 1, by have := s.isLt; omega⟩, .rend, .L)
      | .lend => none
    else
      match cell with
      | .work a => some (s, .work a, .L)
      | .lend => some (if hl : s.val = 2*k+3 then ⟨2, by omega⟩ else ⟨s.val + 1, by have := s.isLt; omega⟩, .lend, .R)
      | .rend => none

section delta
variable (k : Nat)
def stA : Fin (2*k+4) := ⟨0, by omega⟩
def stB : Fin (2*k+4) := ⟨1, by omega⟩
def stC : Fin (2*k+4) := ⟨2, by omega⟩
def stD : Fin (2*k+4) := ⟨3, by omega⟩

theorem dA0 : (evenFam k).δ (stA k) (.work 0) = some (stA k, .work 0, .R) := by
  simp [evenFam, stA]
theorem dA1 : (evenFam k).δ (stA k) (.work 1) = some (stD k, .work 1, .L) := by
  simp [evenFam, stA, stD]
theorem dAr : (evenFam k).δ (stA k) .rend = some (stB k, .rend, .L) := by
  simp [evenFam, stA, stB]
theorem dB0 : (evenFam k).δ (stB k) (.work 0) = some (stA k, .work 1, .R) := by
  simp [evenFam, stA, stB]
theorem dB1 : (evenFam k).δ (stB k) (.work 1) = some (stB k, .work 0, .L) := by
  simp [evenFam, stB]
theorem dC0 : (evenFam k).δ (stC k) (.work 0) = some (stB k, .work 1, .L) := by
  simp [evenFam, stC, stB]
theorem dC1 : (evenFam k).δ (stC k) (.work 1) = some (stC k, .work 1, .R) := by
  simp [evenFam, stC]
theorem dCr : (evenFam k).δ (stC k) .rend = some (stD k, .rend, .L) := by
  simp [evenFam, stC, stD]
theorem dD0 : (evenFam k).δ (stD k) (.work 0) = some (stD k, .work 0, .L) := by
  simp [evenFam, stD]
theorem dD1 : (evenFam k).δ (stD k) (.work 1) = some (stC k, .work 0, .R) := by
  simp [evenFam, stD, stC]
theorem dDl : (evenFam k).δ (stD k) .lend = none := by
  simp [evenFam, stD]
theorem dB_lend0 : (evenFam 0).δ (stB 0) .lend = some (stC 0, .lend, .R) := by
  simp [evenFam, stB, stC]
theorem dB_lend (hk : 1 ≤ k) : (evenFam k).δ (stB k) .lend = some (⟨4, by omega⟩, .lend, .R) := by
  have hk0 : ¬ k = 0 := by omega
  simp [evenFam, stB, hk0]
theorem dSR (i : Nat) (hi : i < k) (a : Fin 2) :
    (evenFam k).δ ⟨4+2*i, by omega⟩ (.work a) = some (⟨4+2*i, by omega⟩, .work a, .R) := by
  have h0 : 4+2*i ≠ 0 := by omega
  have h1 : 4+2*i ≠ 1 := by omega
  have h2 : 4+2*i ≠ 2 := by omega
  have h3 : 4+2*i ≠ 3 := by omega
  have hp : (4+2*i)%2 = 0 := by omega
  simp [evenFam, h0, h1, h2, h3, hp]
theorem dSRr (i : Nat) (hi : i < k) :
    (evenFam k).δ ⟨4+2*i, by omega⟩ .rend = some (⟨5+2*i, by omega⟩, .rend, .L) := by
  have h0 : 4+2*i ≠ 0 := by omega
  have h1 : 4+2*i ≠ 1 := by omega
  have h2 : 4+2*i ≠ 2 := by omega
  have h3 : 4+2*i ≠ 3 := by omega
  have hp : (4+2*i)%2 = 0 := by omega
  simp [evenFam, h0, h1, h2, h3, hp] <;> omega
theorem dSL (i : Nat) (hi : i < k) (a : Fin 2) :
    (evenFam k).δ ⟨5+2*i, by omega⟩ (.work a) = some (⟨5+2*i, by omega⟩, .work a, .L) := by
  have h0 : 5+2*i ≠ 0 := by omega
  have h1 : 5+2*i ≠ 1 := by omega
  have h2 : 5+2*i ≠ 2 := by omega
  have h3 : 5+2*i ≠ 3 := by omega
  have hp : ¬ (5+2*i)%2 = 0 := by omega
  simp [evenFam, h0, h1, h2, h3, hp]
theorem dSLl (i : Nat) (hi : i + 1 < k) :
    (evenFam k).δ ⟨5+2*i, by omega⟩ .lend = some (⟨6+2*i, by omega⟩, .lend, .R) := by
  have h0 : 5+2*i ≠ 0 := by omega
  have h1 : 5+2*i ≠ 1 := by omega
  have h2 : 5+2*i ≠ 2 := by omega
  have h3 : 5+2*i ≠ 3 := by omega
  have hp : ¬ (5+2*i)%2 = 0 := by omega
  have hl : ¬ 5+2*i = 2*k+3 := by omega
  simp [evenFam, h0, h1, h2, h3, hp, hl] <;> omega
theorem dSLl_last (i : Nat) (hi : i + 1 = k) :
    (evenFam k).δ ⟨5+2*i, by omega⟩ .lend = some (stC k, .lend, .R) := by
  have h0 : 5+2*i ≠ 0 := by omega
  have h1 : 5+2*i ≠ 1 := by omega
  have h2 : 5+2*i ≠ 2 := by omega
  have h3 : 5+2*i ≠ 3 := by omega
  have hp : ¬ (5+2*i)%2 = 0 := by omega
  have hl : 5+2*i = 2*k+3 := by omega
  simp [evenFam, h0, h1, h2, h3, hp, hl, stC] <;> omega
end delta

/-! ## Generic step and run lemmas -/
theorem run_one {q : Nat} (M : Machine q) (c c' : Config q) (h : step M c = some c') :
    run M 1 c = some c' := by
  show (step M c).bind (run M 0) = some c'
  rw [h]; rfl

theorem run_trans {q : Nat} (M : Machine q) {c c' c'' : Config q} {s t : Nat}
    (h1 : run M s c = some c') (h2 : run M t c' = some c'') :
    run M (s + t) c = some c'' := by
  rw [run_add, h1]
  simp only [Option.bind_some]
  exact h2

theorem run_chain {q : Nat} (M : Machine q) {c c' c'' : Config q} {a b n : Nat}
    (h1 : run M a c = some c') (h2 : run M b c' = some c'') (hn : n = a + b) :
    run M n c = some c'' := by
  subst hn; exact run_trans M h1 h2

theorem run_zero {q : Nat} (M : Machine q) (c : Config q) : run M 0 c = some c := rfl

theorem read_work' {q : Nat} (s : Fin q) (h : Nat) (tp : List (Fin 2)) (a : Fin 2)
    (h1 : 1 ≤ h) (hget : tp[h-1]? = some a) : read (⟨s, h, tp⟩ : Config q) = .work a := by
  unfold read
  have : h ≠ 0 := by omega
  simp [this, hget]

theorem step_wR {q : Nat} (M : Machine q) (s q' : Fin q) (h : Nat) (tp : List (Fin 2))
    (a w : Fin 2) (h1 : 1 ≤ h) (hle : h ≤ tp.length) (hget : tp[h-1]? = some a)
    (hδ : M.δ s (.work a) = some (q', .work w, .R)) :
    step M (⟨s, h, tp⟩ : Config q) = some ⟨q', h + 1, tp.set (h - 1) w⟩ := by
  have hr := read_work' s h tp a h1 hget
  unfold step
  rw [hr, hδ]
  simp [hle]

theorem step_wL {q : Nat} (M : Machine q) (s q' : Fin q) (h : Nat) (tp : List (Fin 2))
    (a w : Fin 2) (h1 : 1 ≤ h) (hget : tp[h-1]? = some a)
    (hδ : M.δ s (.work a) = some (q', .work w, .L)) :
    step M (⟨s, h, tp⟩ : Config q) = some ⟨q', h - 1, tp.set (h - 1) w⟩ := by
  have hr := read_work' s h tp a h1 hget
  have h0 : h ≠ 0 := by omega
  unfold step
  rw [hr, hδ]
  simp [h0]

theorem step_rendL {q : Nat} (M : Machine q) (s q' : Fin q) (tp : List (Fin 2))
    (hδ : M.δ s .rend = some (q', .rend, .L)) :
    step M (⟨s, tp.length + 1, tp⟩ : Config q) = some ⟨q', tp.length, tp⟩ := by
  have hr : read (⟨s, tp.length + 1, tp⟩ : Config q) = .rend := by
    unfold read
    simp
  unfold step
  rw [hr, hδ]
  simp

theorem step_lendR {q : Nat} (M : Machine q) (s q' : Fin q) (tp : List (Fin 2))
    (hδ : M.δ s .lend = some (q', .lend, .R)) :
    step M (⟨s, 0, tp⟩ : Config q) = some ⟨q', 1, tp⟩ := by
  have hr : read (⟨s, 0, tp⟩ : Config q) = .lend := by
    unfold read
    simp
  unfold step
  rw [hr, hδ]
  simp

theorem step_lend_none {q : Nat} (M : Machine q) (s : Fin q) (tp : List (Fin 2))
    (hδ : M.δ s .lend = none) : step M (⟨s, 0, tp⟩ : Config q) = none := by
  have hr : read (⟨s, 0, tp⟩ : Config q) = .lend := by
    unfold read
    simp
  unfold step
  rw [hr, hδ]

theorem set_at (pre post : List (Fin 2)) (a w : Fin 2) :
    (pre ++ a :: post).set pre.length w = pre ++ w :: post := by
  induction pre with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem stepR_at {q : Nat} (M : Machine q) (s q' : Fin q) (pre post : List (Fin 2)) (a w : Fin 2)
    (hδ : M.δ s (.work a) = some (q', .work w, .R)) :
    step M (⟨s, pre.length + 1, pre ++ a :: post⟩ : Config q) =
      some ⟨q', pre.length + 2, pre ++ w :: post⟩ := by
  rw [step_wR M s q' (pre.length + 1) (pre ++ a :: post) a w (by omega) (by simp)
    (by simp) hδ]
  simp [set_at]

theorem stepL_at {q : Nat} (M : Machine q) (s q' : Fin q) (pre post : List (Fin 2)) (a w : Fin 2)
    (hδ : M.δ s (.work a) = some (q', .work w, .L)) :
    step M (⟨s, pre.length + 1, pre ++ a :: post⟩ : Config q) =
      some ⟨q', pre.length, pre ++ w :: post⟩ := by
  rw [step_wL M s q' (pre.length + 1) (pre ++ a :: post) a w (by omega) (by simp) hδ]
  simp [set_at]


theorem set_self' (tp : List (Fin 2)) (i : Nat) (a : Fin 2) (h : tp[i]? = some a) :
    tp.set i a = tp := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  simp

/-! ## Sweeps over blocks -/
theorem sweepR {q : Nat} (M : Machine q) (s : Fin q) (a b : Fin 2)
    (hδ : M.δ s (.work a) = some (s, .work b, .R)) :
    ∀ (m : Nat) (pre post : List (Fin 2)) (h : Nat) (tp tp' : List (Fin 2)) (h' : Nat),
      h = pre.length + 1 → tp = pre ++ List.replicate m a ++ post →
      h' = pre.length + m + 1 → tp' = pre ++ List.replicate m b ++ post →
      run M m (⟨s, h, tp⟩ : Config q) = some ⟨s, h', tp'⟩ := by
  intro m
  induction m with
  | zero =>
    intro pre post h tp tp' h' hh htp hh' htp'
    subst hh htp hh' htp'
    simp [run]
  | succ m ih =>
    intro pre post h tp tp' h' hh htp hh' htp'
    have htp2 : tp = pre ++ a :: (List.replicate m a ++ post) := by
      rw [htp]; simp [List.replicate_succ]
    subst hh htp2
    have e1 := stepR_at M s s pre (List.replicate m a ++ post) a b hδ
    have e2 := ih (pre ++ [b]) post (pre.length + 2) (pre ++ b :: (List.replicate m a ++ post))
      tp' h' (by simp) (by simp) (by simp; omega) (by rw [htp']; simp [List.replicate_succ])
    exact run_chain M (run_one M _ _ e1) e2 (by omega)

theorem sweepL {q : Nat} (M : Machine q) (s : Fin q) (a b : Fin 2)
    (hδ : M.δ s (.work a) = some (s, .work b, .L)) :
    ∀ (m : Nat) (pre post : List (Fin 2)) (h : Nat) (tp tp' : List (Fin 2)) (h' : Nat),
      h = pre.length + m → tp = pre ++ List.replicate m a ++ post →
      h' = pre.length → tp' = pre ++ List.replicate m b ++ post →
      run M m (⟨s, h, tp⟩ : Config q) = some ⟨s, h', tp'⟩ := by
  intro m
  induction m with
  | zero =>
    intro pre post h tp tp' h' hh htp hh' htp'
    subst hh htp hh' htp'
    simp [run]
  | succ m ih =>
    intro pre post h tp tp' h' hh htp hh' htp'
    have htp2 : tp = (pre ++ List.replicate m a) ++ a :: post := by
      rw [htp]; simp [List.replicate_succ']
    have hh2 : h = (pre ++ List.replicate m a).length + 1 := by simp; omega
    subst hh2 htp2
    have e1 := stepL_at M s s (pre ++ List.replicate m a) post a b hδ
    have e2 := ih pre (b :: post) (pre ++ List.replicate m a).length
      ((pre ++ List.replicate m a) ++ b :: post) tp' h' (by simp) (by simp) hh'
      (by rw [htp']; simp [List.replicate_succ'])
    exact run_chain M (run_one M _ _ e1) e2 (by omega)

/-- Passive right pass over an arbitrary tape. -/
theorem passR {q : Nat} (M : Machine q) (s : Fin q)
    (hδ : ∀ a : Fin 2, M.δ s (.work a) = some (s, .work a, .R)) :
    ∀ (n : Nat) (tp : List (Fin 2)) (h : Nat), h + n = tp.length + 1 → 1 ≤ h →
      run M n (⟨s, h, tp⟩ : Config q) = some ⟨s, tp.length + 1, tp⟩ := by
  intro n
  induction n with
  | zero =>
    intro tp h hn h1
    have : h = tp.length + 1 := by omega
    subst this
    simp [run]
  | succ n ih =>
    intro tp h hn h1
    have hlt : h - 1 < tp.length := by omega
    have hget : tp[h-1]? = some tp[h-1] := List.getElem?_eq_getElem hlt
    have e1 := step_wR M s s h tp tp[h-1] tp[h-1] h1 (by omega) hget (hδ _)
    rw [set_self' tp (h-1) _ hget] at e1
    exact run_chain M (run_one M _ _ e1) (ih tp (h+1) (by omega) (by omega)) (by omega)

/-- Passive left pass over an arbitrary tape. -/
theorem passL {q : Nat} (M : Machine q) (s : Fin q)
    (hδ : ∀ a : Fin 2, M.δ s (.work a) = some (s, .work a, .L)) :
    ∀ (n : Nat) (tp : List (Fin 2)), n ≤ tp.length →
      run M n (⟨s, n, tp⟩ : Config q) = some ⟨s, 0, tp⟩ := by
  intro n
  induction n with
  | zero => intro tp _; simp [run]
  | succ n ih =>
    intro tp hn
    have hlt : n < tp.length := by omega
    have hget : tp[n]? = some tp[n] := List.getElem?_eq_getElem hlt
    have e1 := step_wL M s s (n+1) tp tp[n] tp[n] (by omega) (by simpa using hget) (hδ _)
    simp only [Nat.add_sub_cancel] at e1
    rw [set_self' tp n _ hget] at e1
    exact run_chain M (run_one M _ _ e1) (ih tp (by omega)) (by omega)


/-! ## Equation-style wrappers of the step lemmas -/
theorem stepR_at' {q : Nat} (M : Machine q) (s q' : Fin q) (pre post : List (Fin 2)) (a w : Fin 2)
    (h h' : Nat) (tp tp' : List (Fin 2)) (hh : h = pre.length + 1) (htp : tp = pre ++ a :: post)
    (hh' : h' = pre.length + 2) (htp' : tp' = pre ++ w :: post)
    (hδ : M.δ s (.work a) = some (q', .work w, .R)) :
    run M 1 (⟨s, h, tp⟩ : Config q) = some ⟨q', h', tp'⟩ := by
  subst hh htp hh' htp'
  exact run_one M _ _ (stepR_at M s q' pre post a w hδ)

theorem stepL_at' {q : Nat} (M : Machine q) (s q' : Fin q) (pre post : List (Fin 2)) (a w : Fin 2)
    (h h' : Nat) (tp tp' : List (Fin 2)) (hh : h = pre.length + 1) (htp : tp = pre ++ a :: post)
    (hh' : h' = pre.length) (htp' : tp' = pre ++ w :: post)
    (hδ : M.δ s (.work a) = some (q', .work w, .L)) :
    run M 1 (⟨s, h, tp⟩ : Config q) = some ⟨q', h', tp'⟩ := by
  subst hh htp hh' htp'
  exact run_one M _ _ (stepL_at M s q' pre post a w hδ)

theorem stepRend' {q : Nat} (M : Machine q) (s q' : Fin q) (tp : List (Fin 2)) (h h' : Nat)
    (hh : h = tp.length + 1) (hh' : h' = tp.length)
    (hδ : M.δ s .rend = some (q', .rend, .L)) :
    run M 1 (⟨s, h, tp⟩ : Config q) = some ⟨q', h', tp⟩ := by
  subst hh hh'
  exact run_one M _ _ (step_rendL M s q' tp hδ)

/-! ## The counters -/
section counters
variable (k : Nat)

def f1 : Nat → Nat
  | 0 => 0
  | m + 1 => 2 * f1 m + 2 * m + 2

/-- Phase 1: up-count with the least significant bit on the right. -/
theorem count1 (m : Nat) : ∀ (pre : List (Fin 2)) (h : Nat) (tp tp' : List (Fin 2)),
    h = pre.length + m + 1 → tp = pre ++ List.replicate m 0 → tp' = pre ++ List.replicate m 1 →
    run (evenFam k) (f1 m) (⟨stA k, h, tp⟩ : Config (2*k+4)) = some ⟨stA k, h, tp'⟩ := by
  induction m with
  | zero =>
    intro pre h tp tp' hh htp htp'
    subst htp htp'
    simp [f1, run]
  | succ m ih =>
    intro pre h tp tp' hh htp htp'
    have e1 := ih (pre ++ [0]) h tp (pre ++ 0 :: List.replicate m 1) (by simp; omega)
      (by rw [htp]; simp [List.replicate_succ]) (by simp)
    have e2 := stepRend' (evenFam k) (stA k) (stB k) (pre ++ 0 :: List.replicate m 1) h
      (pre.length + m + 1) (by simp; omega) (by simp; omega) (dAr k)
    have e3 := sweepL (evenFam k) (stB k) 1 0 (dB1 k) m (pre ++ [0]) [] (pre.length + m + 1)
      (pre ++ 0 :: List.replicate m 1) (pre ++ 0 :: List.replicate m 0) (pre.length + 1)
      (by simp; omega) (by simp) (by simp) (by simp)
    have e4 := stepR_at' (evenFam k) (stB k) (stA k) pre (List.replicate m 0) 0 1
      (pre.length + 1) (pre.length + 2) (pre ++ 0 :: List.replicate m 0)
      (pre ++ 1 :: List.replicate m 0) rfl rfl rfl rfl (dB0 k)
    have e5 := sweepR (evenFam k) (stA k) 0 0 (dA0 k) m (pre ++ [1]) [] (pre.length + 2)
      (pre ++ 1 :: List.replicate m 0) (pre ++ 1 :: List.replicate m 0) (pre.length + m + 2)
      (by simp) (by simp) (by simp; omega) (by simp)
    have e6 := ih (pre ++ [1]) (pre.length + m + 2) (pre ++ 1 :: List.replicate m 0) tp'
      (by simp; omega) (by simp) (by rw [htp']; simp [List.replicate_succ])
    have e56 := run_chain (evenFam k) e5 e6 rfl
    have e456 := run_chain (evenFam k) e4 e56 rfl
    have e3456 := run_chain (evenFam k) e3 e456 rfl
    have e23456 := run_chain (evenFam k) e2 e3456 rfl
    have e123456 := run_chain (evenFam k) e1 e23456 rfl
    have hh2 : h = pre.length + m + 2 := by omega
    subst hh2
    exact run_chain (evenFam k) e1 e23456 (by simp only [f1]; omega)


/-! ### δ of the sweeper states, by index -/
theorem dSR' (n : Nat) (h4 : 4 ≤ n) (hlt : n < 2*k+4) (hp : n % 2 = 0) (a : Fin 2) :
    (evenFam k).δ ⟨n, hlt⟩ (.work a) = some (⟨n, hlt⟩, .work a, .R) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  simp [evenFam, h0, h1, h2, h3, hp]

theorem dSRr' (n : Nat) (h4 : 4 ≤ n) (hlt : n < 2*k+4) (hp : n % 2 = 0) :
    (evenFam k).δ ⟨n, hlt⟩ .rend = some (⟨n+1, by omega⟩, .rend, .L) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  simp [evenFam, h0, h1, h2, h3, hp]

theorem dSL' (n : Nat) (h4 : 4 ≤ n) (hlt : n < 2*k+4) (hp : n % 2 = 1) (a : Fin 2) :
    (evenFam k).δ ⟨n, hlt⟩ (.work a) = some (⟨n, hlt⟩, .work a, .L) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have hp' : ¬ n % 2 = 0 := by omega
  simp [evenFam, h0, h1, h2, h3, hp']

theorem dSLl' (n : Nat) (h4 : 4 ≤ n) (hlt : n + 1 < 2*k+4) (hp : n % 2 = 1) :
    (evenFam k).δ ⟨n, by omega⟩ .lend = some (⟨n+1, hlt⟩, .lend, .R) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have hp' : ¬ n % 2 = 0 := by omega
  have hl : ¬ n = 2*k+3 := by omega
  simp [evenFam, h0, h1, h2, h3, hp', hl]

theorem dSLl_last' (n : Nat) (h4 : 4 ≤ n) (hlt : n < 2*k+4) (hp : n % 2 = 1) (hl : n = 2*k+3) :
    (evenFam k).δ ⟨n, hlt⟩ .lend = some (stC k, .lend, .R) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have hp' : ¬ n % 2 = 0 := by omega
  simp [evenFam, h0, h1, h2, h3, hp', hl, stC] <;> omega

/-- Right sweep, bounce on the right marker, left sweep: `2L+1` steps. -/
theorem pairS (tp : List (Fin 2)) (n : Nat) (h4 : 4 ≤ n) (hlt : n + 1 < 2*k+4) (hp : n % 2 = 0) :
    run (evenFam k) (2 * tp.length + 1) (⟨⟨n, by omega⟩, 1, tp⟩ : Config (2*k+4)) =
      some ⟨⟨n+1, hlt⟩, 0, tp⟩ := by
  have e1 := passR (evenFam k) ⟨n, by omega⟩ (dSR' k n h4 (by omega) hp) tp.length tp 1
    (by omega) (by omega)
  have e2 := stepRend' (evenFam k) (⟨n, by omega⟩ : Fin (2*k+4)) ⟨n+1, hlt⟩ tp (tp.length + 1)
    tp.length rfl rfl (dSRr' k n h4 (by omega) hp)
  have e3 := passL (evenFam k) (⟨n+1, hlt⟩ : Fin (2*k+4)) (dSL' k (n+1) (by omega) hlt (by omega))
    tp.length tp (Nat.le_refl _)
  exact run_chain (evenFam k) e1 (run_chain (evenFam k) e2 e3 rfl) (by omega)

/-- `d+1` sweep pairs from state index `n` end in `C` on cell 1. -/
theorem chainS (tp : List (Fin 2)) :
    ∀ (d n : Nat) (h4 : 4 ≤ n) (hp : n % 2 = 0) (hd : n + 2 * (d + 1) = 2*k+4),
    run (evenFam k) ((d + 1) * (2 * tp.length + 2)) (⟨⟨n, by omega⟩, 1, tp⟩ : Config (2*k+4)) =
      some ⟨stC k, 1, tp⟩ := by
  intro d
  induction d with
  | zero =>
    intro n h4 hp hd
    have e1 := pairS k tp n h4 (by omega) hp
    have e2 := run_one (evenFam k) _ _ (step_lendR (evenFam k) (⟨n+1, by omega⟩ : Fin (2*k+4))
      (stC k) tp (dSLl_last' k (n+1) (by omega) (by omega) (by omega) (by omega)))
    exact run_chain (evenFam k) e1 e2 (by omega)
  | succ d ih =>
    intro n h4 hp hd
    have e1 := pairS k tp n h4 (by omega) hp
    have e2 := run_one (evenFam k) _ _ (step_lendR (evenFam k) (⟨n+1, by omega⟩ : Fin (2*k+4))
      (⟨n+2, by omega⟩ : Fin (2*k+4)) tp (dSLl' k (n+1) (by omega) (by omega) (by omega)))
    have e3 := ih (n+2) (by omega) (by omega) (by omega)
    have e12 := run_chain (evenFam k) e1 e2 rfl
    refine run_chain (evenFam k) e12 e3 ?_
    grind

/-- The block: `B` on the left marker passes through the `k` sweep pairs to `C` on cell 1. -/
theorem block (tp : List (Fin 2)) :
    run (evenFam k) (2 * k * (tp.length + 1) + 1) (⟨stB k, 0, tp⟩ : Config (2*k+4)) =
      some ⟨stC k, 1, tp⟩ := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have := run_one (evenFam 0) _ _ (step_lendR (evenFam 0) (stB 0) (stC 0) tp (dB_lend0))
    simpa using this
  · have e1 := run_one (evenFam k) _ _ (step_lendR (evenFam k) (stB k)
      (⟨4, by omega⟩ : Fin (2*k+4)) tp (dB_lend k hk))
    have e2 := chainS k tp (k-1) 4 (by omega) (by omega) (by omega)
    refine run_chain (evenFam k) e1 e2 ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    simp only [Nat.add_sub_cancel]
    grind


def g2 (β : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => 2 * g2 β m + 2 * m + 1 + β

/-- Phase 2: up-count with the least significant bit on cell 1; each carry goes through
the block (cost `β`). -/
theorem count2 (L β : Nat)
    (hblk : ∀ tp : List (Fin 2), tp.length = L →
      run (evenFam k) β (⟨stB k, 0, tp⟩ : Config (2*k+4)) = some ⟨stC k, 1, tp⟩) (m : Nat) :
    ∀ (post tp tp' : List (Fin 2)), m + post.length = L →
      tp = List.replicate m 0 ++ post → tp' = List.replicate m 1 ++ post →
      run (evenFam k) (g2 β m) (⟨stC k, 1, tp⟩ : Config (2*k+4)) = some ⟨stC k, 1, tp'⟩ := by
  induction m with
  | zero =>
    intro post tp tp' hL htp htp'
    subst htp htp'
    simp [g2, run]
  | succ m ih =>
    intro post tp tp' hL htp htp'
    have e1 := ih (0 :: post) tp (List.replicate m 1 ++ 0 :: post) (by simp; omega)
      (by rw [htp]; simp [List.replicate_succ']) rfl
    have e2 := sweepR (evenFam k) (stC k) 1 1 (dC1 k) m [] (0 :: post) 1
      (List.replicate m 1 ++ 0 :: post) (List.replicate m 1 ++ 0 :: post) (m + 1)
      (by simp) (by simp) (by simp) (by simp)
    have e3 := stepL_at' (evenFam k) (stC k) (stB k) (List.replicate m 1) post 0 1 (m + 1) m
      (List.replicate m 1 ++ 0 :: post) (List.replicate m 1 ++ 1 :: post)
      (by simp) rfl (by simp) rfl (dC0 k)
    have e4 := sweepL (evenFam k) (stB k) 1 0 (dB1 k) m [] (1 :: post) m
      (List.replicate m 1 ++ 1 :: post) (List.replicate m 0 ++ 1 :: post) 0
      (by simp) (by simp) (by simp) (by simp)
    have e5 := hblk (List.replicate m 0 ++ 1 :: post) (by simp; omega)
    have e6 := ih (1 :: post) (List.replicate m 0 ++ 1 :: post) tp' (by simp; omega) rfl
      (by rw [htp']; simp [List.replicate_succ'])
    have e56 := run_chain (evenFam k) e5 e6 rfl
    have e456 := run_chain (evenFam k) e4 e56 rfl
    have e3456 := run_chain (evenFam k) e3 e456 rfl
    have e23456 := run_chain (evenFam k) e2 e3456 rfl
    exact run_chain (evenFam k) e1 e23456 (by simp only [g2]; omega)

def hT : Nat → Nat
  | 0 => 0
  | m + 1 => 2 * hT m + 4 * m + 4

/-- The borrow zone count (Lemma G of the paper). -/
theorem countG (m : Nat) : ∀ (pre post tp tp' : List (Fin 2)) (h : Nat), h = pre.length + 1 →
    tp = pre ++ 1 :: (List.replicate m 0 ++ post) → tp' = pre ++ 1 :: (List.replicate m 1 ++ post) →
    run (evenFam k) (hT m) (⟨stD k, h, tp⟩ : Config (2*k+4)) = some ⟨stD k, h, tp'⟩ := by
  induction m with
  | zero =>
    intro pre post tp tp' h hh htp htp'
    subst htp htp'
    simp [hT, run]
  | succ m ih =>
    intro pre post tp tp' h hh htp htp'
    subst hh
    have e1 := ih pre (0 :: post) tp (pre ++ 1 :: (List.replicate m 1 ++ 0 :: post)) _ rfl
      (by rw [htp]; simp [List.replicate_succ']) rfl
    have e2 := stepR_at' (evenFam k) (stD k) (stC k) pre (List.replicate m 1 ++ 0 :: post) 1 0
      _ (pre.length + 2) (pre ++ 1 :: (List.replicate m 1 ++ 0 :: post))
      (pre ++ 0 :: (List.replicate m 1 ++ 0 :: post)) rfl rfl rfl rfl (dD1 k)
    have e3 := sweepR (evenFam k) (stC k) 1 1 (dC1 k) m (pre ++ [0]) (0 :: post) (pre.length + 2)
      (pre ++ 0 :: (List.replicate m 1 ++ 0 :: post)) (pre ++ 0 :: (List.replicate m 1 ++ 0 :: post))
      (pre.length + m + 2) (by simp) (by simp) (by simp; omega) (by simp)
    have e4 := stepL_at' (evenFam k) (stC k) (stB k) (pre ++ [0] ++ List.replicate m 1) post 0 1
      (pre.length + m + 2) (pre.length + m + 1)
      (pre ++ 0 :: (List.replicate m 1 ++ 0 :: post))
      (pre ++ 0 :: (List.replicate m 1 ++ 1 :: post))
      (by simp; omega) (by simp) (by simp; omega) (by simp) (dC0 k)
    have e5 := sweepL (evenFam k) (stB k) 1 0 (dB1 k) m (pre ++ [0]) (1 :: post)
      (pre.length + m + 1) (pre ++ 0 :: (List.replicate m 1 ++ 1 :: post))
      (pre ++ 0 :: (List.replicate m 0 ++ 1 :: post)) (pre.length + 1)
      (by simp; omega) (by simp) (by simp) (by simp)
    have e6 := stepR_at' (evenFam k) (stB k) (stA k) pre (List.replicate m 0 ++ 1 :: post) 0 1
      (pre.length + 1) (pre.length + 2) (pre ++ 0 :: (List.replicate m 0 ++ 1 :: post))
      (pre ++ 1 :: (List.replicate m 0 ++ 1 :: post)) rfl rfl rfl rfl (dB0 k)
    have e7 := sweepR (evenFam k) (stA k) 0 0 (dA0 k) m (pre ++ [1]) (1 :: post) (pre.length + 2)
      (pre ++ 1 :: (List.replicate m 0 ++ 1 :: post)) (pre ++ 1 :: (List.replicate m 0 ++ 1 :: post))
      (pre.length + m + 2) (by simp) (by simp) (by simp; omega) (by simp)
    have e8 := stepL_at' (evenFam k) (stA k) (stD k) (pre ++ [1] ++ List.replicate m 0) post 1 1
      (pre.length + m + 2) (pre.length + m + 1)
      (pre ++ 1 :: (List.replicate m 0 ++ 1 :: post)) (pre ++ 1 :: (List.replicate m 0 ++ 1 :: post))
      (by simp; omega) (by simp) (by simp; omega) (by simp) (dA1 k)
    have e9 := sweepL (evenFam k) (stD k) 0 0 (dD0 k) m (pre ++ [1]) (1 :: post)
      (pre.length + m + 1) (pre ++ 1 :: (List.replicate m 0 ++ 1 :: post))
      (pre ++ 1 :: (List.replicate m 0 ++ 1 :: post)) (pre.length + 1)
      (by simp; omega) (by simp) (by simp) (by simp)
    have e10 := ih pre (1 :: post) (pre ++ 1 :: (List.replicate m 0 ++ 1 :: post)) tp' _ rfl rfl
      (by rw [htp']; simp [List.replicate_succ'])
    have e9' := run_chain (evenFam k) e9 e10 rfl
    have e8' := run_chain (evenFam k) e8 e9' rfl
    have e7' := run_chain (evenFam k) e7 e8' rfl
    have e6' := run_chain (evenFam k) e6 e7' rfl
    have e5' := run_chain (evenFam k) e5 e6' rfl
    have e4' := run_chain (evenFam k) e4 e5' rfl
    have e3' := run_chain (evenFam k) e3 e4' rfl
    have e2' := run_chain (evenFam k) e2 e3' rfl
    refine run_chain (evenFam k) e1 e2' ?_
    simp only [hT]; omega

theorem countG_full (z : Nat) (pre : List (Fin 2)) (h h' : Nat) (tp tp' : List (Fin 2))
    (hh : h = pre.length + 1) (hh' : h' = pre.length + z + 2) (htp : tp = pre ++ 1 :: List.replicate z 0)
    (htp' : tp' = pre ++ 0 :: List.replicate z 1) :
    run (evenFam k) (hT z + 1 + z) (⟨stD k, h, tp⟩ : Config (2*k+4)) = some ⟨stC k, h', tp'⟩ := by
  have e1 := countG k z pre [] tp (pre ++ 1 :: List.replicate z 1) h hh (by rw [htp]; simp)
    (by simp)
  have e2 := stepR_at' (evenFam k) (stD k) (stC k) pre (List.replicate z 1) 1 0 h (pre.length + 2)
    (pre ++ 1 :: List.replicate z 1) (pre ++ 0 :: List.replicate z 1) hh rfl rfl rfl (dD1 k)
  have e3 := sweepR (evenFam k) (stC k) 1 1 (dC1 k) z (pre ++ [0]) [] (pre.length + 2)
    (pre ++ 0 :: List.replicate z 1) tp' h' (by simp) (by simp) (by simp; omega) (by rw [htp']; simp)
  exact run_chain (evenFam k) e1 (run_chain (evenFam k) e2 e3 rfl) (by omega)

def s3 : Nat → Nat
  | 0 => 0
  | m + 1 => 2 * s3 m + (m + (hT m + 1 + m) + 1)

/-- Phase 3: down-count with the least significant bit on the right. -/
theorem count3 (m : Nat) : ∀ (pre : List (Fin 2)) (h : Nat) (tp tp' : List (Fin 2)),
    h = pre.length + m → tp = pre ++ List.replicate m 1 → tp' = pre ++ List.replicate m 0 →
    run (evenFam k) (s3 m) (⟨stD k, h, tp⟩ : Config (2*k+4)) = some ⟨stD k, h, tp'⟩ := by
  induction m with
  | zero =>
    intro pre h tp tp' hh htp htp'
    subst htp htp'
    simp [s3, run]
  | succ m ih =>
    intro pre h tp tp' hh htp htp'
    have e1 := ih (pre ++ [1]) h tp (pre ++ 1 :: List.replicate m 0) (by simp; omega)
      (by rw [htp]; simp [List.replicate_succ]) (by simp)
    have e2 := sweepL (evenFam k) (stD k) 0 0 (dD0 k) m (pre ++ [1]) [] h
      (pre ++ 1 :: List.replicate m 0) (pre ++ 1 :: List.replicate m 0) (pre.length + 1)
      (by simp; omega) (by simp) (by simp) (by simp)
    have e3 := countG_full k m pre (pre.length + 1) (pre.length + m + 2)
      (pre ++ 1 :: List.replicate m 0) (pre ++ 0 :: List.replicate m 1) rfl rfl rfl rfl
    have e4 := stepRend' (evenFam k) (stC k) (stD k) (pre ++ 0 :: List.replicate m 1)
      (pre.length + m + 2) h (by simp; omega) (by simp; omega) (dCr k)
    have e5 := ih (pre ++ [0]) h (pre ++ 0 :: List.replicate m 1) tp'
      (by simp; omega) (by simp) (by rw [htp']; simp [List.replicate_succ])
    have e45 := run_chain (evenFam k) e4 e5 rfl
    have e345 := run_chain (evenFam k) e3 e45 rfl
    have e2345 := run_chain (evenFam k) e2 e345 rfl
    refine run_chain (evenFam k) e1 e2345 ?_
    simp only [s3]; omega


/-! ## Closed forms of the step counts -/
theorem f1_closed (m : Nat) : f1 m + 2 * m + 4 = 4 * 2 ^ m := by
  induction m with
  | zero => simp [f1]
  | succ m ih => simp only [f1, Nat.pow_succ]; omega

theorem g2_closed (c m : Nat) : g2 (c + 1) m + 2 * m + 4 + c = 4 * 2 ^ m + c * 2 ^ m := by
  induction m with
  | zero => simp [g2]
  | succ m ih => simp only [g2, Nat.pow_succ]; grind

theorem hT_closed (m : Nat) : hT m + 4 * m + 8 = 8 * 2 ^ m := by
  induction m with
  | zero => simp [hT]
  | succ m ih => simp only [hT, Nat.pow_succ]; omega

theorem s3_closed (m : Nat) : s3 m + 8 * 2 ^ m = 4 * m * 2 ^ m + 2 * m + 8 := by
  induction m with
  | zero => simp [s3]
  | succ m ih =>
    have h := hT_closed m
    simp only [s3, Nat.pow_succ]
    grind

/-- Total step count of the run. -/
def totalT (k L : Nat) : Nat :=
  L + f1 L + 1 + L + (2*k*(L+1)+1) + g2 (2*k*(L+1)+1) L + L + 1 + s3 L + L

theorem totalT_closed (k L : Nat) :
    totalT k L = ((2*k+4)*L + 2*k) * 2^L + 2*L + 3 := by
  have h1 := f1_closed L
  have h2 := g2_closed (2*k*(L+1)) L
  have h3 := s3_closed L
  unfold totalT
  grind

theorem bbStartL_eq (k L : Nat) :
    bbStartL (2*k+4) L (by omega) = (⟨stA k, 1, List.replicate L 0⟩ : Config (2*k+4)) := rfl

/-- **Runtime of the even family on a tape of length `L`.** -/
theorem evenFam_run (k L : Nat) :
    run (evenFam k) (totalT k L) (bbStartL (2*k+4) L (by omega)) =
      some ⟨stD k, 0, List.replicate L 0⟩ := by
  rw [bbStartL_eq]
  have p1 := sweepR (evenFam k) (stA k) 0 0 (dA0 k) L [] [] 1 (List.replicate L 0)
    (List.replicate L 0) (L + 1) (by simp) (by simp) (by simp) (by simp)
  have p2 := count1 k L [] (L + 1) (List.replicate L 0) (List.replicate L 1)
    (by simp) (by simp) (by simp)
  have p3 := stepRend' (evenFam k) (stA k) (stB k) (List.replicate L 1) (L + 1) L
    (by simp) (by simp) (dAr k)
  have p4 := sweepL (evenFam k) (stB k) 1 0 (dB1 k) L [] [] L (List.replicate L 1)
    (List.replicate L 0) 0 (by simp) (by simp) (by simp) (by simp)
  have p5 : run (evenFam k) (2*k*(L+1)+1) (⟨stB k, 0, List.replicate L 0⟩ : Config (2*k+4)) =
      some ⟨stC k, 1, List.replicate L 0⟩ := by
    simpa using block k (List.replicate L 0)
  have hblk : ∀ tp : List (Fin 2), tp.length = L →
      run (evenFam k) (2*k*(L+1)+1) (⟨stB k, 0, tp⟩ : Config (2*k+4)) = some ⟨stC k, 1, tp⟩ := by
    intro tp htp
    have := block k tp
    rw [htp] at this
    exact this
  have p6 := count2 k L (2*k*(L+1)+1) hblk L [] (List.replicate L 0) (List.replicate L 1)
    (by simp) (by simp) (by simp)
  have p7 := sweepR (evenFam k) (stC k) 1 1 (dC1 k) L [] [] 1 (List.replicate L 1)
    (List.replicate L 1) (L + 1) (by simp) (by simp) (by simp) (by simp)
  have p8 := stepRend' (evenFam k) (stC k) (stD k) (List.replicate L 1) (L + 1) L
    (by simp) (by simp) (dCr k)
  have p9 := count3 k L [] L (List.replicate L 1) (List.replicate L 0) (by simp) (by simp)
    (by simp)
  have p10 := sweepL (evenFam k) (stD k) 0 0 (dD0 k) L [] [] L (List.replicate L 0)
    (List.replicate L 0) 0 (by simp) (by simp) (by simp) (by simp)
  have q := run_chain (evenFam k) p1 (run_chain (evenFam k) p2 (run_chain (evenFam k) p3
    (run_chain (evenFam k) p4 (run_chain (evenFam k) p5 (run_chain (evenFam k) p6
    (run_chain (evenFam k) p7 (run_chain (evenFam k) p8 (run_chain (evenFam k) p9 p10 rfl)
    rfl) rfl) rfl) rfl) rfl) rfl) rfl) rfl
  refine run_chain (evenFam k) q (run_zero _ _) ?_
  simp only [totalT]; omega

/-- **Main theorem.** -/
theorem evenFam_halts (k L : Nat) (hL : 1 ≤ L) :
    HaltsAt (evenFam k) (bbStartL (2*k+4) L (by omega))
      (((2*k+4)*L + 2*k) * 2^L + 2*L + 3) := by
  rw [← totalT_closed]
  exact ⟨_, evenFam_run k L, step_lend_none _ _ _ (dDl k)⟩

end counters
end DLBAParity.EvenFam

namespace DLBAParity.EvenFam
open DLBAParity
/-- Diagonal: `E_k` on `bbStart (2k+4)` halts after `(n²+n-4)·2ⁿ + 2n + 3` steps (n = 2k+4). -/
theorem evenFam_diag (k : Nat) :
    HaltsAt (evenFam k) (bbStart (2*k+4) (by omega))
      (((2*k+4)*(2*k+4) + 2*k) * 2^(2*k+4) + 2*(2*k+4) + 3) :=
  evenFam_halts k (2*k+4) (by omega)

/-- The diagonal value is `(n²+n-4)·2ⁿ + 2n + 3`. -/
theorem evenFam_diag_value (n k : Nat) (hn : n = 2*k+4) :
    ((2*k+4)*(2*k+4) + 2*k) * 2^(2*k+4) + 2*(2*k+4) + 3 = (n*n + n - 4) * 2^n + 2*n + 3 := by
  subst hn
  have : (2*k+4)*(2*k+4) + (2*k+4) - 4 = (2*k+4)*(2*k+4) + 2*k := by omega
  rw [this]

theorem evenFam_diag_gt (k : Nat) :
    (2*k+4)*(2*k+4) * 2^(2*k+4) + (2*k+4) <
      ((2*k+4)*(2*k+4) + 2*k) * 2^(2*k+4) + 2*(2*k+4) + 3 := by
  have : (2*k+4)*(2*k+4) * 2^(2*k+4) ≤ ((2*k+4)*(2*k+4) + 2*k) * 2^(2*k+4) :=
    Nat.mul_le_mul_right _ (by omega)
  omega
end DLBAParity.EvenFam

namespace DP017
open DLBAParity DLBAParity.EvenFam

/-- DP-017 for every even `n ≥ 4`: a machine halting in the interior from `bbStart n`
is beaten by `evenFam ((n-4)/2)`. -/
theorem interior_shorter_even (n : Nat) (h : 0 < n) (hev : n % 2 = 0) (h4 : 4 ≤ n)
    (M : Machine n) (t p : Nat)
    (hh : HaltsAtCell M (bbStart n h) t p) (h1 : 1 ≤ p) (h2 : p ≤ n) :
    ∃ (M' : Machine n) (t' : Nat), HaltsAt M' (bbStart n h) t' ∧ t < t' := by
  have hb := interior_halt_bound n h M t p hh h1 h2
  obtain ⟨k, rfl⟩ : ∃ k, n = 2*k+4 := ⟨(n-4)/2, by omega⟩
  refine ⟨evenFam k, _, evenFam_diag k, ?_⟩
  have := evenFam_diag_gt k
  omega
end DP017

namespace DLBAParity.Solved
open DLBAParity

/-- **DP-017.** Champions never halt in the interior. -/
theorem InteriorHaltsShorter : Targets.InteriorHaltsShorter := by
  intro n h M t p hh h1 h2
  by_cases hodd : n % 2 = 1
  · exact DP017.interior_shorter_odd n h hodd M t p hh h1 h2
  · have hev : n % 2 = 0 := by omega
    by_cases h4 : 4 ≤ n
    · exact DP017.interior_shorter_even n h hev h4 M t p hh h1 h2
    · have h2' : n = 2 := by omega
      subst h2'
      exact DP017.interior_shorter_2 h M t p hh h1 h2
end DLBAParity.Solved

#print axioms DLBAParity.Solved.InteriorHaltsShorter
