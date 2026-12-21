import DLBAParity.Lemmas

/-!
# HwDec4 base: reachability, generic step / walk lemmas, the MSB-first binary block `enc`.
All lemmas are about an arbitrary machine `M` with the named table entries, so they can be
reused for any machine that contains the fragment.
-/
namespace DLBAParity.HwDec4

/-- `c` reaches `c'` in some number of steps (no halting in between). -/
def Reach {q : Nat} (M : Machine q) (c c' : Config q) : Prop := ∃ k, run M k c = some c'

theorem Reach.refl {q : Nat} (M : Machine q) (c : Config q) : Reach M c c := ⟨0, rfl⟩

theorem Reach.trans {q : Nat} {M : Machine q} {a b c : Config q}
    (h1 : Reach M a b) (h2 : Reach M b c) : Reach M a c := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  exact ⟨k + l, by rw [run_add, hk, Option.bind_some, hl]⟩

theorem Reach.of_step {q : Nat} {M : Machine q} {a b : Config q} (h : step M a = some b) :
    Reach M a b := ⟨1, by show (step M a).bind (run M 0) = some b; rw [h]; rfl⟩

theorem Reach.step_trans {q : Nat} {M : Machine q} {a b c : Config q}
    (h : step M a = some b) (h2 : Reach M b c) : Reach M a c := (Reach.of_step h).trans h2

/-- Halting with the first work cell `b`, from a reachable halting configuration. -/
theorem work0_of_reach {q : Nat} {M : Machine q} {c c' : Config q} {b : Fin 2}
    (h : Reach M c c') (hs : step M c' = none) (h0 : c'.tape[0]? = some b) :
    HaltsWithWork0 M c b := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, c', hk, hs, h0⟩

theorem getElem?_mid (A B : List (Fin 2)) (a : Fin 2) : (A ++ a :: B)[A.length]? = some a := by
  simp

theorem set_mid (A B : List (Fin 2)) (a b : Fin 2) : (A ++ a :: B).set A.length b = A ++ b :: B := by
  simp

theorem read_mid {q : Nat} (s : Fin q) (A B : List (Fin 2)) (a : Fin 2) :
    read (⟨s, A.length + 1, A ++ a :: B⟩ : Config q) = .work a := by
  simp [read]

/-- A step on a work cell moving right. -/
theorem stepR {q : Nat} (M : Machine q) {s s' : Fin q} {a b : Fin 2} (A B : List (Fin 2))
    (hδ : M.δ s (.work a) = some (s', .work b, .R)) :
    step M ⟨s, A.length + 1, A ++ a :: B⟩ = some ⟨s', A.length + 2, A ++ b :: B⟩ := by
  simp only [step, read_mid, hδ, Nat.add_sub_cancel, set_mid]
  have : A.length + 1 ≤ (A ++ a :: B).length := by simp
  simp [this]

/-- A step on a work cell moving left. -/
theorem stepL {q : Nat} (M : Machine q) {s s' : Fin q} {a b : Fin 2} (A B : List (Fin 2))
    (hδ : M.δ s (.work a) = some (s', .work b, .L)) :
    step M ⟨s, A.length + 1, A ++ a :: B⟩ = some ⟨s', A.length, A ++ b :: B⟩ := by
  simp only [step, read_mid, hδ, Nat.add_sub_cancel, set_mid]
  simp

/-- A step on the left end marker moving right. -/
theorem stepLend {q : Nat} (M : Machine q) {s s' : Fin q} (T : List (Fin 2))
    (hδ : M.δ s .lend = some (s', .lend, .R)) :
    step M ⟨s, 0, T⟩ = some ⟨s', 1, T⟩ := by
  simp [step, read, hδ]

/-- Halting on the left end marker when the entry is undefined. -/
theorem stepLend_none {q : Nat} (M : Machine q) {s : Fin q} (T : List (Fin 2))
    (hδ : M.δ s .lend = none) : step M ⟨s, 0, T⟩ = none := by
  simp [step, read, hδ]

/-- Walk right over a block of `a`s, writing `b`s. -/
theorem walkR {q : Nat} (M : Machine q) {s : Fin q} {a b : Fin 2}
    (hδ : M.δ s (.work a) = some (s, .work b, .R)) :
    ∀ (k : Nat) (A B : List (Fin 2)),
      Reach M ⟨s, A.length + 1, A ++ List.replicate k a ++ B⟩
        ⟨s, A.length + 1 + k, A ++ List.replicate k b ++ B⟩ := by
  intro k
  induction k with
  | zero => intro A B; exact Reach.refl _ _
  | succ k ih =>
    intro A B
    have e1 : A ++ List.replicate (k + 1) a ++ B = A ++ a :: (List.replicate k a ++ B) := by
      simp [List.replicate_succ]
    have h1 := stepR M A (List.replicate k a ++ B) hδ
    have h2 := ih (A ++ [b]) B
    have e2 : (A ++ [b]).length + 1 = A.length + 2 := by simp
    have e3 : A ++ [b] ++ List.replicate k a ++ B = A ++ b :: (List.replicate k a ++ B) := by simp
    have e4 : A ++ [b] ++ List.replicate k b ++ B = A ++ List.replicate (k + 1) b ++ B := by
      simp [List.replicate_succ]
    have e5 : A.length + 2 + k = A.length + 1 + (k + 1) := by omega
    rw [e2, e3, e4, e5] at h2
    rw [e1]
    exact Reach.step_trans h1 h2

/-- Walk left over a block of `a`s, writing `b`s (head starts on the last cell of the block,
ends on the cell left of it). -/
theorem walkL {q : Nat} (M : Machine q) {s : Fin q} {a b : Fin 2}
    (hδ : M.δ s (.work a) = some (s, .work b, .L)) :
    ∀ (k : Nat) (A B : List (Fin 2)),
      Reach M ⟨s, A.length + k, A ++ List.replicate k a ++ B⟩
        ⟨s, A.length, A ++ List.replicate k b ++ B⟩ := by
  intro k
  induction k with
  | zero => intro A B; simpa using Reach.refl M _
  | succ k ih =>
    intro A B
    have e1 : A ++ List.replicate (k + 1) a ++ B = (A ++ List.replicate k a) ++ a :: B := by
      simp [List.replicate_succ']
    have h1 := stepL M (A ++ List.replicate k a) B hδ
    have e2 : (A ++ List.replicate k a).length + 1 = A.length + (k + 1) := by simp; omega
    have e3 : (A ++ List.replicate k a).length = A.length + k := by simp
    rw [e2, e3] at h1
    have h2 := ih A (b :: B)
    have e4 : A ++ List.replicate k a ++ b :: B = (A ++ List.replicate k a) ++ b :: B := by simp
    have e5 : A ++ List.replicate k b ++ b :: B = A ++ List.replicate (k + 1) b ++ B := by
      simp [List.replicate_succ']
    rw [e4, e5] at h2
    rw [e1]
    exact Reach.step_trans h1 h2

/-! ## The binary block, most significant bit first -/

/-- `enc n v`: the low `n` bits of `v`, most significant first (cell `n` = bit 0). -/
def enc : Nat → Nat → List (Fin 2)
  | 0, _ => []
  | n + 1, v => enc n (v / 2) ++ [if v % 2 = 1 then 1 else 0]

theorem enc_length : ∀ n v, (enc n v).length = n
  | 0, _ => rfl
  | n + 1, v => by simp [enc, enc_length n]

theorem enc_zero : ∀ n, enc n 0 = List.replicate n 0
  | 0 => rfl
  | n + 1 => by simp [enc, enc_zero n, List.replicate_succ']

theorem enc_max : ∀ n, enc n (2 ^ n - 1) = List.replicate n 1
  | 0 => rfl
  | n + 1 => by
    have h1 : (2 ^ (n + 1) - 1) % 2 = 1 := by
      rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := n); omega
    have h2 : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by
      rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := n); omega
    simp [enc, h1, h2, enc_max n, List.replicate_succ']

/-- Decrement: the bits of `v+1` and `v` differ in a final `1 0…0` / `0 1…1` pattern. -/
theorem enc_dec : ∀ n v, v + 1 < 2 ^ n →
    ∃ p t, enc n (v + 1) = p ++ 1 :: List.replicate t 0 ∧ enc n v = p ++ 0 :: List.replicate t 1
  | 0, v, h => by simp at h
  | n + 1, v, h => by
    rw [Nat.pow_succ] at h
    by_cases hv : v % 2 = 0
    · refine ⟨enc n (v / 2), 0, ?_, ?_⟩
      · have a1 : (v + 1) % 2 = 1 := by omega
        have a2 : (v + 1) / 2 = v / 2 := by omega
        simp [enc, a1, a2]
      · simp [enc, hv]
    · have a1 : (v + 1) % 2 = 0 := by omega
      have a2 : (v + 1) / 2 = v / 2 + 1 := by omega
      have hv1 : v % 2 = 1 := by omega
      obtain ⟨p, t, h1, h2⟩ := enc_dec n (v / 2) (by omega)
      refine ⟨p, t + 1, ?_, ?_⟩
      · simp [enc, a1, a2, h1, List.replicate_succ']
      · simp [enc, hv1, h2, List.replicate_succ']

end DLBAParity.HwDec4

namespace DLBAParity.HwDec4

theorem Reach.cast {q : Nat} {M : Machine q} {s s' : Fin q} {h h' g g' : Nat}
    {T T' U U' : List (Fin 2)} (hr : Reach M ⟨s, h, T⟩ ⟨s', h', T'⟩)
    (e1 : h = g) (e2 : T = U) (e3 : h' = g') (e4 : T' = U') : Reach M ⟨s, g, U⟩ ⟨s', g', U'⟩ := by
  subst e1 e2 e3 e4; exact hr

/-- A step on the right end marker moving left. -/
theorem stepRend {q : Nat} (M : Machine q) {s s' : Fin q} (T : List (Fin 2))
    (hδ : M.δ s .rend = some (s', .rend, .L)) :
    step M ⟨s, T.length + 1, T⟩ = some ⟨s', T.length, T⟩ := by
  simp [step, read, hδ]

/-- `encL n v`: the low `n` bits of `v`, least significant first. -/
def encL : Nat → Nat → List (Fin 2)
  | 0, _ => []
  | n + 1, v => (if v % 2 = 1 then 1 else 0) :: encL n (v / 2)

theorem encL_length : ∀ n v, (encL n v).length = n
  | 0, _ => rfl
  | n + 1, v => by simp [encL, encL_length n]

theorem encL_zero : ∀ n, encL n 0 = List.replicate n 0
  | 0 => rfl
  | n + 1 => by simp [encL, encL_zero n, List.replicate_succ]

theorem encL_max : ∀ n, encL n (2 ^ n - 1) = List.replicate n 1
  | 0 => rfl
  | n + 1 => by
    have h1 : (2 ^ (n + 1) - 1) % 2 = 1 := by
      rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := n); omega
    have h2 : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by
      rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := n); omega
    simp [encL, h1, h2, encL_max n, List.replicate_succ]

theorem encL_dec : ∀ n v, v + 1 < 2 ^ n →
    ∃ p t, encL n (v + 1) = List.replicate t 0 ++ 1 :: p ∧ encL n v = List.replicate t 1 ++ 0 :: p
  | 0, v, h => by simp at h
  | n + 1, v, h => by
    rw [Nat.pow_succ] at h
    by_cases hv : v % 2 = 0
    · refine ⟨encL n (v / 2), 0, ?_, ?_⟩
      · have a1 : (v + 1) % 2 = 1 := by omega
        have a2 : (v + 1) / 2 = v / 2 := by omega
        simp [encL, a1, a2]
      · simp [encL, hv]
    · have a1 : (v + 1) % 2 = 0 := by omega
      have a2 : (v + 1) / 2 = v / 2 + 1 := by omega
      have hv1 : v % 2 = 1 := by omega
      obtain ⟨p, t, h1, h2⟩ := encL_dec n (v / 2) (by omega)
      refine ⟨p, t + 1, ?_, ?_⟩
      · simp [encL, a1, a2, h1, List.replicate_succ]
      · simp [encL, hv1, h2, List.replicate_succ]

end DLBAParity.HwDec4

/-!
# S6U generic raw helpers: walks over mixed bits, and the pre-check iteration (HwDec4 phase-1 port).
-/
namespace DLBAParity.HwDec6.Raw
open DLBAParity.HwDec4

theorem walkR_any {q : Nat} (M : Machine q) {s : Fin q}
    (h0 : M.δ s (.work 0) = some (s, .work 0, .R)) (h1 : M.δ s (.work 1) = some (s, .work 1, .R)) :
    ∀ (B A : List (Fin 2)), Reach M ⟨s, A.length + 1, A ++ B⟩ ⟨s, (A ++ B).length + 1, A ++ B⟩
  | [], A => by simpa using Reach.refl M _
  | x :: B, A => by
    have hs := stepR M A B (show M.δ s (.work x) = some (s, .work x, .R) by
      rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> assumption)
    have ih := walkR_any M h0 h1 B (A ++ [x])
    refine Reach.step_trans hs (Reach.cast ih (by simp) (by simp) (by simp <;> omega) (by simp))

theorem walkL_any {q : Nat} (M : Machine q) {s : Fin q}
    (h0 : M.δ s (.work 0) = some (s, .work 0, .L)) (h1 : M.δ s (.work 1) = some (s, .work 1, .L)) :
    ∀ (k : Nat) (A B : List (Fin 2)), A.length = k → Reach M ⟨s, A.length, A ++ B⟩ ⟨s, 0, A ++ B⟩
  | 0, A, B, h => by simp at h; subst h; exact Reach.refl _ _
  | k + 1, A, B, h => by
    rcases List.eq_nil_or_concat A with h0' | ⟨A', x, rfl⟩
    · subst h0'; simp at h
    · have hs := stepL M A' B (show M.δ s (.work x) = some (s, .work x, .L) by
        rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> assumption)
      rw [show (A'.concat x).length = A'.length + 1 by simp, show A'.concat x ++ B = A' ++ x :: B by simp]
      exact Reach.step_trans hs (walkL_any M h0 h1 k A' (x :: B) (by simp at h; omega))

/-! ## One pre-check iteration (two R-ones erased, one counter one written) -/

structure IterSpec {q : Nat} (M : Machine q) (P1 Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 F : Fin q) : Prop where
  p0 : M.δ P1 (.work 0) = some (P1, .work 0, .R)
  p1 : M.δ P1 (.work 1) = some (P1, .work 1, .R)
  pr : M.δ P1 .rend = some (Q1, .rend, .L)
  q1a : M.δ Q1 (.work 1) = some (Q1, .work 1, .L)
  q1b : M.δ Q1 (.work 0) = some (Q2, .work 0, .L)
  q2a : M.δ Q2 (.work 0) = some (Q2, .work 0, .L)
  q2b : M.δ Q2 (.work 1) = some (Q3, .work 0, .L)
  q3a : M.δ Q3 (.work 0) = some (F, .work 0, .L)
  q3b : M.δ Q3 (.work 1) = some (Q4, .work 1, .R)
  q4a : M.δ Q4 (.work 0) = some (Q4, .work 0, .R)
  q4b : M.δ Q4 (.work 1) = some (Q4, .work 1, .R)
  q4r : M.δ Q4 .rend = some (Q5, .rend, .L)
  q5a : M.δ Q5 (.work 1) = some (Q5, .work 1, .L)
  q5b : M.δ Q5 (.work 0) = some (Q6, .work 0, .L)
  q6a : M.δ Q6 (.work 0) = some (Q6, .work 0, .L)
  q6b : M.δ Q6 (.work 1) = some (Q7, .work 0, .L)
  q7a : M.δ Q7 (.work 0) = some (F, .work 0, .L)
  q7b : M.δ Q7 (.work 1) = some (Q8, .work 1, .R)
  q8a : M.δ Q8 (.work 0) = some (Q8, .work 0, .R)
  q8b : M.δ Q8 (.work 1) = some (Q9, .work 1, .L)
  q8r : M.δ Q8 .rend = some (Q9, .rend, .L)

theorem repc (a : Fin 2) : ∀ (b : Nat) (L : List (Fin 2)), a :: (List.replicate b a ++ L) = List.replicate b a ++ a :: L
  | 0, _ => rfl
  | b + 1, L => by simp [List.replicate_succ, repc a b L]

theorem cons_rep (a : Fin 2) (c : Nat) : a :: List.replicate c a = List.replicate c a ++ [a] := by
  rw [← List.replicate_succ, List.replicate_succ']

section iter
variable {q : Nat} {M : Machine q} {P1 Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 F : Fin q}

/-- From the right end, erase the rightmost one of `1^r` left of `0^z 1^c`: `Q1` → (`Q3` on the cell left of it). -/
theorem erase1 {Qa Qb Qc : Fin q}
    (ha : M.δ Qa (.work 1) = some (Qa, .work 1, .L)) (hb : M.δ Qa (.work 0) = some (Qb, .work 0, .L))
    (hc : M.δ Qb (.work 0) = some (Qb, .work 0, .L)) (hd : M.δ Qb (.work 1) = some (Qc, .work 0, .L))
    (X : List (Fin 2)) (r z c : Nat) :
    Reach M ⟨Qa, (X ++ List.replicate (r + 1) 1 ++ List.replicate (z + 1) 0 ++ List.replicate c 1).length,
        X ++ List.replicate (r + 1) 1 ++ List.replicate (z + 1) 0 ++ List.replicate c 1⟩
      ⟨Qc, (X ++ List.replicate r 1).length, X ++ List.replicate r 1 ++ List.replicate (z + 2) 0 ++ List.replicate c 1⟩ := by
  have a1 := walkL M ha c (X ++ List.replicate (r + 1) 1 ++ List.replicate (z + 1) 0) []
  have a2 := stepL M (X ++ List.replicate (r + 1) 1 ++ List.replicate z 0) (List.replicate c 1) hb
  have a3 := walkL M hc z (X ++ List.replicate (r + 1) 1) (0 :: List.replicate c 1)
  have a4 := stepL M (X ++ List.replicate r 1) (List.replicate z 0 ++ 0 :: List.replicate c 1) hd
  refine (Reach.cast a1 (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans ?_
  refine (Reach.cast (Reach.of_step a2) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans ?_
  refine (Reach.cast a3 (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans ?_
  exact Reach.cast (Reach.of_step a4) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep])

/-- **One iteration, success** (`r ≥ 3`). -/
theorem iter_ok (hs : IterSpec M P1 Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 F) (Y : List (Fin 2)) (r z c : Nat) (A B : List (Fin 2))
    (hAB : A ++ B = Y ++ 0 :: List.replicate (r + 3) 1 ++ List.replicate (z + 1) 0 ++ List.replicate c 1) :
    Reach M ⟨P1, A.length + 1, A ++ B⟩
      ⟨Q9, (Y ++ 0 :: List.replicate (r + 1) 1 ++ List.replicate (z + 2) 0).length + 1,
        Y ++ 0 :: List.replicate (r + 1) 1 ++ List.replicate (z + 3) 0 ++ List.replicate c 1⟩ := by
  generalize hX : Y ++ [0] = X
  have eX : ∀ L : List (Fin 2), Y ++ 0 :: L = X ++ L := by intro L; rw [← hX]; simp
  simp only [eX] at hAB ⊢
  have w1 := walkR_any M hs.p0 hs.p1 B A
  rw [hAB] at w1
  have s1 := stepRend M (X ++ List.replicate (r + 3) 1 ++ List.replicate (z + 1) 0 ++ List.replicate c 1) hs.pr
  have e1 := erase1 hs.q1a hs.q1b hs.q2a hs.q2b X (r + 2) z c
  have s2 := stepR M (X ++ List.replicate (r + 1) 1) (List.replicate (z + 2) 0 ++ List.replicate c 1)
    (show M.δ Q3 (.work 1) = some (Q4, .work 1, .R) from hs.q3b)
  have w2 := walkR_any M hs.q4a hs.q4b (List.replicate (z + 2) 0 ++ List.replicate c 1) (X ++ List.replicate (r + 2) 1)
  have s3 := stepRend M (X ++ List.replicate (r + 2) 1 ++ List.replicate (z + 2) 0 ++ List.replicate c 1) hs.q4r
  have e2 := erase1 hs.q5a hs.q5b hs.q6a hs.q6b X (r + 1) (z + 1) c
  have s4 := stepR M (X ++ List.replicate r 1) (List.replicate (z + 3) 0 ++ List.replicate c 1)
    (show M.δ Q7 (.work 1) = some (Q8, .work 1, .R) from hs.q7b)
  have w3 := walkR M hs.q8a (z + 3) (X ++ List.replicate (r + 1) 1) (List.replicate c 1)
  have fin : Reach M ⟨Q8, (X ++ List.replicate (r + 1) 1 ++ List.replicate (z + 3) 0).length + 1,
      X ++ List.replicate (r + 1) 1 ++ List.replicate (z + 3) 0 ++ List.replicate c 1⟩
      ⟨Q9, (X ++ List.replicate (r + 1) 1 ++ List.replicate (z + 2) 0).length + 1,
        X ++ List.replicate (r + 1) 1 ++ List.replicate (z + 3) 0 ++ List.replicate c 1⟩ := by
    cases c with
    | zero =>
      have := stepRend M (X ++ List.replicate (r + 1) 1 ++ List.replicate (z + 3) 0) hs.q8r
      exact Reach.cast (Reach.of_step this) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep])
    | succ c =>
      have := stepL M (X ++ List.replicate (r + 1) 1 ++ List.replicate (z + 3) 0) (List.replicate c 1) hs.q8b
      exact Reach.cast (Reach.of_step this) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep])
        (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep])
  rw [hAB]
  refine w1.trans (Reach.step_trans s1 ?_)
  refine (Reach.cast e1 (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans ?_
  refine (Reach.cast (Reach.of_step s2) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans ?_
  refine (Reach.cast w2 (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans ?_
  refine Reach.step_trans (by simpa using s3) ?_
  refine (Reach.cast e2 (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans ?_
  refine (Reach.cast (Reach.of_step s4) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans ?_
  refine (Reach.cast w3 (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans ?_
  refine Reach.cast fin (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl

/-- **One iteration, failure** (`r ∈ {1, 2}`): the machine reaches `F` on a work cell. -/
theorem iter_fail (hs : IterSpec M P1 Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 F) (Y : List (Fin 2)) (r z c : Nat) (A B : List (Fin 2))
    (hr : 1 ≤ r) (hr2 : r ≤ 2)
    (hAB : A ++ B = Y ++ 0 :: List.replicate r 1 ++ List.replicate (z + 1) 0 ++ List.replicate c 1) :
    ∃ C D, Reach M ⟨P1, A.length + 1, A ++ B⟩ ⟨F, C.length, C ++ D⟩ ∧ (C ++ D).length = (A ++ B).length := by
  generalize hX : Y ++ [0] = X
  have eX : ∀ L : List (Fin 2), Y ++ 0 :: L = X ++ L := by intro L; rw [← hX]; simp
  simp only [eX] at hAB
  have w1 := walkR_any M hs.p0 hs.p1 B A
  rw [hAB] at w1 ⊢
  obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + 1 := ⟨r - 1, by omega⟩
  have s1 := stepRend M (X ++ List.replicate (r0 + 1) 1 ++ List.replicate (z + 1) 0 ++ List.replicate c 1) hs.pr
  have e1 := erase1 hs.q1a hs.q1b hs.q2a hs.q2b X r0 z c
  have pre := w1.trans (Reach.step_trans s1 (Reach.cast e1 (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl))
  rcases (show r0 = 0 ∨ r0 = 1 by omega) with rfl | rfl
  · have s2 := stepL M Y (List.replicate (z + 2) 0 ++ List.replicate c 1)
      (show M.δ Q3 (.work 0) = some (F, .work 0, .L) from hs.q3a)
    refine ⟨Y, 0 :: (List.replicate (z + 2) 0 ++ List.replicate c 1), pre.trans ?_, ?_⟩
    · exact Reach.cast (Reach.of_step s2) (by rw [← hX]; simp) (by rw [← hX]; simp) rfl rfl
    · rw [← hX]; simp; omega
  · have s2 := stepR M X (List.replicate (z + 2) 0 ++ List.replicate c 1)
      (show M.δ Q3 (.work 1) = some (Q4, .work 1, .R) from hs.q3b)
    have w2 := walkR_any M hs.q4a hs.q4b (List.replicate (z + 2) 0 ++ List.replicate c 1) (X ++ [1])
    have s3 := stepRend M (X ++ List.replicate 1 1 ++ List.replicate (z + 2) 0 ++ List.replicate c 1) hs.q4r
    have e2 := erase1 hs.q5a hs.q5b hs.q6a hs.q6b X 0 (z + 1) c
    have s4 := stepL M Y (List.replicate (z + 3) 0 ++ List.replicate c 1)
      (show M.δ Q7 (.work 0) = some (F, .work 0, .L) from hs.q7a)
    refine ⟨Y, 0 :: (List.replicate (z + 3) 0 ++ List.replicate c 1), pre.trans ?_, ?_⟩
    · refine (Reach.cast (Reach.of_step s2) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans ?_
      refine (Reach.cast w2 (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans ?_
      refine Reach.step_trans (by simpa using s3) ?_
      refine (Reach.cast e2 (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans ?_
      exact Reach.cast (Reach.of_step s4) (by rw [← hX]; simp) (by rw [← hX]; simp) rfl rfl
    · rw [← hX]; simp; omega

end iter

/-! ## The hole part of a `h` iteration: move the hole of the n-block one cell right -/

structure HoleSpec {q : Nat} (M : Machine q) (Q9 Q10 Q11 Q12 H2 P1h P1x : Fin q) : Prop where
  q9 : M.δ Q9 (.work 0) = some (Q10, .work 1, .L)
  q10a : M.δ Q10 (.work 0) = some (Q10, .work 0, .L)
  q10b : M.δ Q10 (.work 1) = some (Q11, .work 1, .L)
  q11a : M.δ Q11 (.work 1) = some (Q11, .work 1, .L)
  q11b : M.δ Q11 (.work 0) = some (Q12, .work 0, .L)
  q12a : M.δ Q12 (.work 1) = some (Q12, .work 1, .L)
  q12b : M.δ Q12 (.work 0) = some (H2, .work 1, .R)
  q12l : M.δ Q12 .lend = some (H2, .lend, .R)
  h1 : M.δ H2 (.work 1) = some (P1h, .work 0, .R)
  h0 : M.δ H2 (.work 0) = some (P1x, .work 0, .R)

structure H2Spec {q : Nat} (M : Machine q) (Q12 H2 P1h P1x : Fin q) : Prop where
  q12a : M.δ Q12 (.work 1) = some (Q12, .work 1, .L)
  q12b : M.δ Q12 (.work 0) = some (H2, .work 1, .R)
  q12l : M.δ Q12 .lend = some (H2, .lend, .R)
  h1 : M.δ H2 (.work 1) = some (P1h, .work 0, .R)
  h0 : M.δ H2 (.work 0) = some (P1x, .work 0, .R)

/-- The n-block with its hole: `j = 0` no hole, `1 ≤ j ≤ n` hole at cell `j`. -/
def hY (n j : Nat) : List (Fin 2) :=
  if j = 0 then List.replicate n 1 else List.replicate (j - 1) 1 ++ 0 :: List.replicate (n - j) 1

section hole
variable {q : Nat} {M : Machine q} {Q9 Q10 Q11 Q12 H2 P1h P1x : Fin q}

theorem hole_pre (hs : HoleSpec M Q9 Q10 Q11 Q12 H2 P1h P1x) (Y : List (Fin 2)) (ra z c : Nat) :
    Reach M ⟨Q9, (Y ++ 0 :: List.replicate (ra + 1) 1 ++ List.replicate z 0).length + 1,
        Y ++ 0 :: List.replicate (ra + 1) 1 ++ List.replicate (z + 1) 0 ++ List.replicate c 1⟩
      ⟨Q12, Y.length, Y ++ 0 :: List.replicate (ra + 1) 1 ++ List.replicate z 0 ++ List.replicate (c + 1) 1⟩ := by
  have s1 := stepL M (Y ++ 0 :: List.replicate (ra + 1) 1 ++ List.replicate z 0) (List.replicate c 1) hs.q9
  have w1 := walkL M hs.q10a z (Y ++ 0 :: List.replicate (ra + 1) 1) (1 :: List.replicate c 1)
  have s2 := stepL M (Y ++ 0 :: List.replicate ra 1) (List.replicate z 0 ++ 1 :: List.replicate c 1) hs.q10b
  have w2 := walkL M hs.q11a ra (Y ++ [0]) (1 :: (List.replicate z 0 ++ 1 :: List.replicate c 1))
  have s3 := stepL M Y (List.replicate ra 1 ++ 1 :: (List.replicate z 0 ++ 1 :: List.replicate c 1)) hs.q11b
  refine (Reach.cast (Reach.of_step s1) rfl (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans ?_
  refine (Reach.cast w1 (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans ?_
  refine (Reach.cast (Reach.of_step s2) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans ?_
  refine (Reach.cast w2 (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl).trans ?_
  exact Reach.cast (Reach.of_step s3) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep])

/-- **Hole step.** `j < n`: hole moves to `j + 1`, back in `P1h`; `j = n`: hole refilled, `P1x`. -/
theorem hole_step (hs : HoleSpec M Q9 Q10 Q11 Q12 H2 P1h P1x) (n j : Nat) (hn : 1 ≤ n) (hj : j ≤ n) (W : List (Fin 2)) :
    (j < n → ∃ A B, A ++ B = hY n (j + 1) ++ 0 :: W ∧
      Reach M ⟨Q12, (hY n j).length, hY n j ++ 0 :: W⟩ ⟨P1h, A.length + 1, A ++ B⟩) ∧
    (j = n → ∃ A B, A ++ B = List.replicate n 1 ++ 0 :: W ∧
      Reach M ⟨Q12, (hY n j).length, hY n j ++ 0 :: W⟩ ⟨P1x, A.length + 1, A ++ B⟩) := by
  by_cases h0 : j = 0
  · subst h0
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have w := walkL M hs.q12a (n' + 1) [] (0 :: W)
    have s1 := stepLend M (List.replicate (n' + 1) 1 ++ 0 :: W) hs.q12l
    have s2 := stepR M [] (List.replicate n' 1 ++ 0 :: W) hs.h1
    refine ⟨fun _ => ⟨[0], List.replicate n' 1 ++ 0 :: W, by simp [hY], ?_⟩, fun h => by omega⟩
    refine (Reach.cast w (by simp [hY]) (by simp [hY]) rfl rfl).trans ?_
    refine Reach.step_trans (by simpa using s1) ?_
    exact Reach.cast (Reach.of_step s2) (by simp) (by simp [List.replicate_succ]) (by simp) (by simp)
  · obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
    have hYe : hY n (a + 1) = List.replicate a 1 ++ 0 :: List.replicate (n - (a + 1)) 1 := by simp [hY]
    rw [hYe]
    have w := walkL M hs.q12a (n - (a + 1)) (List.replicate a 1 ++ [0]) (0 :: W)
    have s1 := stepR M (List.replicate a 1) (List.replicate (n - (a + 1)) 1 ++ 0 :: W) hs.q12b
    have pre : Reach M ⟨Q12, (List.replicate a (1 : Fin 2) ++ 0 :: List.replicate (n - (a + 1)) 1).length,
        List.replicate a 1 ++ 0 :: List.replicate (n - (a + 1)) 1 ++ 0 :: W⟩
        ⟨H2, a + 2, List.replicate (a + 1) 1 ++ (List.replicate (n - (a + 1)) 1 ++ 0 :: W)⟩ := by
      refine (Reach.cast w (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl).trans ?_
      exact Reach.cast (Reach.of_step s1) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep])
    refine ⟨fun hlt => ?_, fun heq => ?_⟩
    · obtain ⟨b, hb⟩ : ∃ b, n - (a + 1) = b + 1 := ⟨n - (a + 1) - 1, by omega⟩
      rw [hb] at pre ⊢
      have s2 := stepR M (List.replicate (a + 1) 1) (List.replicate b 1 ++ 0 :: W) hs.h1
      refine ⟨List.replicate (a + 1) 1 ++ [0], List.replicate b 1 ++ 0 :: W, ?_, ?_⟩
      · simp [hY]; rw [show n - (a + 2) = b by omega]
      · refine pre.trans (Reach.cast (Reach.of_step s2) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]))
    · rw [show n - (a + 1) = 0 by omega] at pre ⊢
      have s2 := stepR M (List.replicate (a + 1) 1) W hs.h0
      refine ⟨List.replicate (a + 1) 1 ++ [0], W, ?_, ?_⟩
      · subst heq; simp
      · refine pre.trans (Reach.cast (Reach.of_step s2) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]))

/-- **Hole step** (only the fill/move part), explicit positions. -/
theorem hole_step2 (hs : H2Spec M Q12 H2 P1h P1x) (n j : Nat) (hn : 1 ≤ n) (hj : j ≤ n) (W : List (Fin 2)) :
    (j < n → Reach M ⟨Q12, (hY n j).length, hY n j ++ 0 :: W⟩
      ⟨P1h, (List.replicate j 1 ++ [0]).length + 1, List.replicate j 1 ++ 0 :: (List.replicate (n - j - 1) 1 ++ 0 :: W)⟩) ∧
    (j = n → Reach M ⟨Q12, (hY n j).length, hY n j ++ 0 :: W⟩
      ⟨P1x, (List.replicate n 1 ++ [0]).length + 1, List.replicate n 1 ++ 0 :: W⟩) := by
  by_cases h0 : j = 0
  · subst h0
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have w := walkL M hs.q12a (n' + 1) [] (0 :: W)
    have s1 := stepLend M (List.replicate (n' + 1) 1 ++ 0 :: W) hs.q12l
    have s2 := stepR M [] (List.replicate n' 1 ++ 0 :: W) hs.h1
    refine ⟨fun _ => ?_, fun h => by omega⟩
    refine (Reach.cast w (by simp [hY]) (by simp [hY]) rfl rfl).trans ?_
    refine Reach.step_trans (by simpa using s1) ?_
    exact Reach.cast (Reach.of_step s2) (by simp) (by simp [List.replicate_succ]) (by simp) (by simp)
  · obtain ⟨a, rfl⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
    have hYe : hY n (a + 1) = List.replicate a 1 ++ 0 :: List.replicate (n - (a + 1)) 1 := by simp [hY]
    rw [hYe]
    have w := walkL M hs.q12a (n - (a + 1)) (List.replicate a 1 ++ [0]) (0 :: W)
    have s1 := stepR M (List.replicate a 1) (List.replicate (n - (a + 1)) 1 ++ 0 :: W) hs.q12b
    have pre : Reach M ⟨Q12, (List.replicate a (1 : Fin 2) ++ 0 :: List.replicate (n - (a + 1)) 1).length,
        List.replicate a 1 ++ 0 :: List.replicate (n - (a + 1)) 1 ++ 0 :: W⟩
        ⟨H2, a + 2, List.replicate (a + 1) 1 ++ (List.replicate (n - (a + 1)) 1 ++ 0 :: W)⟩ := by
      refine (Reach.cast w (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl).trans ?_
      exact Reach.cast (Reach.of_step s1) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep])
    refine ⟨fun hlt => ?_, fun heq => ?_⟩
    · obtain ⟨b, hb⟩ : ∃ b, n - (a + 1) = b + 1 := ⟨n - (a + 1) - 1, by omega⟩
      rw [hb] at pre
      have s2 := stepR M (List.replicate (a + 1) 1) (List.replicate b 1 ++ 0 :: W) hs.h1
      rw [show n - (a + 1) - 1 = b by omega, hb]
      exact pre.trans (Reach.cast (Reach.of_step s2) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]))
    · rw [show n - (a + 1) = 0 by omega] at pre ⊢
      have s2 := stepR M (List.replicate (a + 1) 1) W hs.h0
      subst heq
      exact pre.trans (Reach.cast (Reach.of_step s2) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]))

end hole

/-! ## The `h` phase: n + 1 iterations with the moving hole -/

section hphase
variable {q : Nat} {M : Machine q} {P1 Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 F Q10 Q11 Q12 H2 P1x : Fin q}

theorem hY_len (n j : Nat) (hj : j ≤ n) : (hY n j).length = n := by
  unfold hY; split <;> simp <;> omega

theorem hphase (hi : IterSpec M P1 Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 F) (hh : HoleSpec M Q9 Q10 Q11 Q12 H2 P1 P1x)
    (n R : Nat) (hn : 1 ≤ n) : ∀ (k j : Nat), j + k = n → ∀ (A B : List (Fin 2)),
    A ++ B = hY n j ++ 0 :: List.replicate (R - 2 * j) 1 ++ List.replicate (j + 2) 0 ++ List.replicate j 1 →
    2 * j + 1 ≤ R →
    (2 * n + 3 ≤ R → ∃ A' B', A' ++ B' = List.replicate n 1 ++ 0 :: List.replicate (R - 2 * (n + 1)) 1 ++
        List.replicate (n + 3) 0 ++ List.replicate (n + 1) 1 ∧
      Reach M ⟨P1, A.length + 1, A ++ B⟩ ⟨P1x, A'.length + 1, A' ++ B'⟩) ∧
    (R < 2 * n + 3 → ∃ C D, Reach M ⟨P1, A.length + 1, A ++ B⟩ ⟨F, C.length, C ++ D⟩ ∧
      (C ++ D).length = (A ++ B).length)
  | k, j, hjk, A, B, hAB, hR => by
    by_cases h3 : 3 ≤ R - 2 * j
    · obtain ⟨r, hr⟩ : ∃ r, R - 2 * j = r + 3 := ⟨R - 2 * j - 3, by omega⟩
      rw [hr] at hAB
      have a1 := iter_ok hi (hY n j) r (j + 1) j A B hAB
      have a2 := hole_pre hh (hY n j) r (j + 1 + 2) j
      have a12 := a1.trans (Reach.cast a2 (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) rfl rfl)
      obtain ⟨hlt, heq⟩ := hole_step hh n j hn (by omega)
        (List.replicate (r + 1) 1 ++ List.replicate (j + 1 + 2) 0 ++ List.replicate (j + 1) 1)
      by_cases hjn : j < n
      · obtain ⟨A2, B2, hAB2, a3⟩ := hlt hjn
        have ih := hphase hi hh n R hn (k - 1) (j + 1) (by omega) A2 B2
          (by rw [hAB2, show R - 2 * (j + 1) = r + 1 by omega]; simp) (by omega)
        have a123 := a12.trans (Reach.cast a3 rfl (by simp) rfl rfl)
        refine ⟨fun h => ?_, fun h => ?_⟩
        · obtain ⟨A', B', e, r'⟩ := ih.1 h
          exact ⟨A', B', e, a123.trans r'⟩
        · obtain ⟨C, D, r', hl⟩ := ih.2 h
          refine ⟨C, D, a123.trans r', ?_⟩
          rw [hl, hAB2, hAB]; simp [hY_len n (j + 1) (by omega), hY_len n j (by omega)]; omega
      · have hj : j = n := by omega
        obtain ⟨A2, B2, hAB2, a3⟩ := heq hj
        refine ⟨fun _ => ⟨A2, B2, ?_, a12.trans (Reach.cast a3 rfl (by simp) rfl rfl)⟩, fun h => by omega⟩
        rw [hAB2, show R - 2 * (n + 1) = r + 1 by omega, ← hj]; simp
    · obtain ⟨C, D, r', hl⟩ := iter_fail hi (hY n j) (R - 2 * j) (j + 1) j A B (by omega) (by omega) hAB
      exact ⟨fun h => by omega, fun _ => ⟨C, D, r', hl⟩⟩

end hphase

/-! ## An `x` iteration (no hole), then step right into the next tag -/

theorem xiter {q : Nat} {M : Machine q} {P1 Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 F Nx : Fin q}
    (hi : IterSpec M P1 Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 F) (h9 : M.δ Q9 (.work 0) = some (Nx, .work 1, .R))
    (X : List (Fin 2)) (r z c : Nat) (A B : List (Fin 2))
    (hAB : A ++ B = X ++ 0 :: List.replicate r 1 ++ List.replicate (z + 1) 0 ++ List.replicate c 1) (hr : 1 ≤ r) :
    (3 ≤ r → Reach M ⟨P1, A.length + 1, A ++ B⟩
      ⟨Nx, (X ++ 0 :: List.replicate (r - 2) 1 ++ List.replicate (z + 2) 0).length + 2,
        X ++ 0 :: List.replicate (r - 2) 1 ++ List.replicate (z + 2) 0 ++ List.replicate (c + 1) 1⟩) ∧
    (r < 3 → ∃ C D, Reach M ⟨P1, A.length + 1, A ++ B⟩ ⟨F, C.length, C ++ D⟩ ∧ (C ++ D).length = (A ++ B).length) := by
  refine ⟨fun h3 => ?_, fun h3 => iter_fail hi X r z c A B hr (by omega) hAB⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 3 := ⟨r - 3, by omega⟩
  have a1 := iter_ok hi X r' z c A B hAB
  have s := stepR M (X ++ 0 :: List.replicate (r' + 1) 1 ++ List.replicate (z + 2) 0) (List.replicate c 1) h9
  refine a1.trans (Reach.cast (Reach.of_step s) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]) (by first | rfl | (simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep] <;> omega) | simp [List.replicate_succ', DLBAParity.HwDec6.Raw.repc, DLBAParity.HwDec6.Raw.cons_rep]))

theorem walkR_set1 {q : Nat} (M : Machine q) {s : Fin q}
    (h0 : M.δ s (.work 0) = some (s, .work 1, .R)) (h1 : M.δ s (.work 1) = some (s, .work 1, .R)) :
    ∀ (B A : List (Fin 2)), Reach M ⟨s, A.length + 1, A ++ B⟩ ⟨s, (A ++ B).length + 1, A ++ List.replicate B.length 1⟩
  | [], A => by simpa using Reach.refl M _
  | x :: B, A => by
    have hs := stepR M A B (show M.δ s (.work x) = some (s, .work 1, .R) by
      rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> assumption)
    have ih := walkR_set1 M h0 h1 B (A ++ [1])
    refine Reach.step_trans hs (Reach.cast ih (by simp) (by simp) (by simp <;> omega) (by simp [List.replicate_succ]))

/-- A ladder of distinct states over ones, moving right. -/
theorem ladderR {q : Nat} (M : Machine q) (c : Nat → Fin q) (v : Nat)
    (h : ∀ k, k < v → M.δ (c k) (.work 1) = some (c (k + 1), .work 1, .R)) (A B : List (Fin 2)) :
    ∀ j, j ≤ v → Reach M ⟨c 0, A.length + 1, A ++ List.replicate j 1 ++ B⟩
      ⟨c j, A.length + 1 + j, A ++ List.replicate j 1 ++ B⟩
  | 0, _ => by simpa using Reach.refl M _
  | j + 1, hj => by
    have ih := ladderR M c v h A (1 :: B) j (by omega)
    have hs := stepR M (A ++ List.replicate j 1) B (h j (by omega))
    have e : A ++ List.replicate (j + 1) 1 ++ B = A ++ List.replicate j 1 ++ 1 :: B := by
      simp [List.replicate_succ']
    rw [e]
    exact ih.trans (Reach.cast (Reach.of_step hs) (by simp <;> omega) (by simp) (by simp <;> omega) (by simp))

end DLBAParity.HwDec6.Raw
