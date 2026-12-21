import DLBAProofs.ChampT5L
import DLBAProofs.ChampMain
import DLBAProofs.SweepLadder

/-!
# T5: for odd n ≥ 5 no champion law holds on infinitely many L, hence ¬ ChampAlpha n α (item 5)

Lower bound: `DLBAParity.Champ.odd_lower` (`ChampMain`, spliced 5-state base, coefficient n - 2/3).
Upper bound: `ChampStab.t4L` (this directory, coefficient n - 1/4).  Only the integrality of α is used.
-/
namespace DLBAParity.ChampT5
open DLBAParity

/-- `L·2^L` eventually beats any `A·2^L + B·L + D`. -/
theorem ev_lt (A B D L : Nat) (hL : A + B + D + 1 ≤ L) : A * 2 ^ L + B * L + D < L * 2 ^ L := by
  have hP : L < 2 ^ L := Nat.lt_two_pow_self
  generalize 2 ^ L = P at hP ⊢
  have h1 : (A + B + D + 1) * P ≤ L * P := Nat.mul_le_mul_right _ hL
  have h2 : B * L ≤ B * P := Nat.mul_le_mul_left _ (by omega)
  have h3 : D * 1 ≤ D * P := Nat.mul_le_mul_left _ (by omega)
  have e : (A + B + D + 1) * P = A * P + B * P + D * P + P := by grind
  omega

theorem mul_le_abs (β : Int) (P : Nat) : β * (P : Int) ≤ ((β.natAbs * P : Nat) : Int) := by
  rw [Int.natCast_mul]
  exact Int.mul_le_mul_of_nonneg_right Int.le_natAbs (Int.natCast_nonneg _)

theorem law_eq (α : Nat) (β γ δ : Int) (L : Nat) :
    lawValue α β γ δ L = ((α * (L * 2 ^ L) : Nat) : Int) + β * ((2 ^ L : Nat) : Int) + γ * (L : Int) + δ := by
  unfold lawValue
  rw [Int.add_mul, Int.natCast_mul, Int.natCast_mul, Int.mul_assoc]

/-- **T5, per law.**  Odd `n ≥ 5`: for every `α, β, γ, δ`, `ChampLawAt n L α β γ δ` fails for every
`L ≥ 9(|β| + |γ| + |δ| + n) + 40`. -/
theorem champLaw_eventually_false (n α : Nat) (β γ δ : Int) (hn : 5 ≤ n) (hodd : n % 2 = 1)
    (L : Nat) (hL : 9 * (β.natAbs + γ.natAbs + δ.natAbs + n) + 40 ≤ L) :
    ¬ ChampLawAt n L α β γ δ := by
  intro ⟨hup, h2, M2, t2, hh2, heq⟩
  obtain ⟨h1, M1, t1, hh1, hlow⟩ := Champ.odd_lower n L hn hodd
  have ht1 := hup h1 M1 t1 hh1
  have ht2 := ChampStab.t4L n L h2 hodd (by omega) M2 t2 hh2
  rw [law_eq] at ht1 heq
  have hb := mul_le_abs β (2 ^ L)
  have hb' := mul_le_abs (-β) (2 ^ L)
  rw [Int.natAbs_neg, Int.neg_mul] at hb'
  have hg := mul_le_abs γ L
  have hg' := mul_le_abs (-γ) L
  rw [Int.natAbs_neg, Int.neg_mul] at hg'
  have hd : δ ≤ (δ.natAbs : Int) := Int.le_natAbs
  have hd' : -δ ≤ (δ.natAbs : Int) := by have := @Int.le_natAbs (-δ); rwa [Int.natAbs_neg] at this
  have hc : (if L % 2 = 1 then 46 else 26) ≤ 46 := by split <;> omega
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hLP : L * 1 ≤ L * 2 ^ L := Nat.mul_le_mul_left _ Nat.one_le_two_pow
  have hLP2 : L ≤ 2 ^ L := Nat.le_of_lt Nat.lt_two_pow_self
  generalize β.natAbs = B at hb hb' hL
  generalize γ.natAbs = G at hg hg' hL
  generalize δ.natAbs = D at hd hd' hL
  generalize β * ((2 ^ L : Nat) : Int) = bP at hb hb' ht1 heq
  generalize γ * (L : Int) = gL at hg hg' ht1 heq
  rcases Nat.lt_or_ge α (k + 1) with hα | hα
  · -- α ≤ n - 1: the law is below the lower bound
    have hαX : α * (L * 2 ^ L) ≤ k * (L * 2 ^ L) := Nat.mul_le_mul_right _ (by omega)
    have hev := ev_lt (9 * B + 35) (9 * G) (9 * D + 46) L (by omega)
    have e1 : 9 * (k + 1) * (L * 2 ^ L) = 9 * (k * (L * 2 ^ L)) + 9 * (L * 2 ^ L) := by grind
    have e2 : 9 * (k + 1) * 2 ^ L = 9 * (k * 2 ^ L) + 9 * 2 ^ L := by grind
    have e3 : (9 * B + 35) * 2 ^ L = 9 * (B * 2 ^ L) + 35 * 2 ^ L := by grind
    have e4 : 9 * G * L = 9 * (G * L) := by grind
    have e5 : G * L ≤ G * 2 ^ L := Nat.mul_le_mul_left _ hLP2
    omega
  · -- α ≥ n: the law is above the upper bound t4L
    have hαX : (k + 1) * (L * 2 ^ L) ≤ α * (L * 2 ^ L) := Nat.mul_le_mul_right _ hα
    have hev := ev_lt (4 * B + 4 * k + 2) (4 * G) (4 * D + 4) L (by omega)
    have e1 : ((4 * (k + 1) - 1) * L + 4 * (k + 1) - 2) * 2 ^ L =
        4 * (k * (L * 2 ^ L)) + 3 * (L * 2 ^ L) + 4 * (k * 2 ^ L) + 2 * 2 ^ L := by
      rw [show 4 * (k + 1) - 1 = 4 * k + 3 by omega,
        show (4 * k + 3) * L + 4 * (k + 1) - 2 = (4 * k + 3) * L + (4 * k + 2) by omega]
      grind
    have e2 : (k + 1) * (L * 2 ^ L) = k * (L * 2 ^ L) + L * 2 ^ L := by grind
    have e3 : (4 * B + 4 * k + 2) * 2 ^ L = 4 * (B * 2 ^ L) + 4 * (k * 2 ^ L) + 2 * 2 ^ L := by grind
    have e4 : 4 * G * L = 4 * (G * L) := by grind
    omega

/-- **T5.** Odd `n ≥ 5`: `ChampAlpha n α` is false for every `α`. -/
theorem not_champAlpha_odd (n α : Nat) (hn : 5 ≤ n) (hodd : n % 2 = 1) : ¬ ChampAlpha n α := by
  intro ⟨⟨β, γ, δ, hinf⟩, _⟩
  obtain ⟨L, hL, hlaw⟩ := hinf (9 * (β.natAbs + γ.natAbs + δ.natAbs + n) + 40)
  exact champLaw_eventually_false n α β γ δ hn hodd L hL hlaw

end DLBAParity.ChampT5

/-!
# Item 6 (part): which α can satisfy clause 1 of `ChampAlpha n α`

`LawIO n α` := clause 1 of `ChampAlpha n α` (some law with leading coefficient α holds for infinitely many L).
* `a1_bound`      : A1 on tape L (from `ChampStab.t1_gen`): t ≤ (nL + n)·2^L + L − 1.
* `lawIO_le`      : LawIO n α → α ≤ n (every n).
* `lawIO_odd`     : odd n ≥ 3, LawIO n α → α = n − 1 (lower bound = upstream sweep ladder `oddLadder_halts_L`,
                    upper bound = `ChampStab.t4L`).
* `champAlpha_le`, `champAlpha_odd3` (ChampAlpha 3 α → α = 2), `champAlpha_unique`, `not_champAlpha_zero`.
-/
namespace DLBAParity.ChampT5
open DLBAParity

def LawIO (n α : Nat) : Prop := ∃ (β γ δ : Int), ∀ N, ∃ L, N ≤ L ∧ ChampLawAt n L α β γ δ

/-- A1 on a tape of `L` cells (crossing counts, any table). -/
theorem a1_bound (n L : Nat) (h : 0 < n) (hL : 1 ≤ L) (M : Machine n) (t : Nat)
    (hh : HaltsAt M (bbStartL n L h) t) : t + 1 ≤ (n * L + n) * 2 ^ L + L := by
  have ht := ChampStab.t1_gen M (bbStartL n L h) L hL (by simp [bbStartL]) rfl t hh
  have hAB := ChampStab.nR_nL_le M
  have hmin : min (ChampStab.nR M) (ChampStab.nL M) ≤ n := by
    rcases Nat.le_total (ChampStab.nR M) (ChampStab.nL M) with hab | hab
    · rw [Nat.min_eq_left hab]; omega
    · rw [Nat.min_eq_right hab]; omega
  generalize ChampStab.nR M = A at hAB ht hmin
  generalize ChampStab.nL M = B at hAB ht hmin
  generalize min A B = c at ht hmin
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at ht
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  generalize 2 ^ m = u at ht
  have k1 : (A + B) * u ≤ (2 * n) * u := Nat.mul_le_mul_right _ (by omega)
  have k2 : m * (2 * c * u + 1) ≤ m * (2 * n * u + 1) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ hmin)) _)
  have e1 : 2 * B * u + 2 * A * u = 2 * ((A + B) * u) := by grind
  have e2 : (n * (m + 1) + n) * (2 * u) = 2 * ((2 * n) * u) + m * (2 * n * u) := by grind
  have e3 : m * (2 * n * u + 1) = m * (2 * n * u) + m := by grind
  omega

/-- Every law that holds infinitely often has `α ≤ n`. -/
theorem lawIO_le (n α : Nat) (hio : LawIO n α) : α ≤ n := by
  obtain ⟨β, γ, δ, hinf⟩ := hio
  apply Classical.byContradiction
  intro hα
  obtain ⟨L, hL, hlaw⟩ := hinf (β.natAbs + γ.natAbs + δ.natAbs + n + 3)
  obtain ⟨_, h2, M2, t2, hh2, heq⟩ := hlaw
  have ht2 := a1_bound n L h2 (by omega) M2 t2 hh2
  rw [law_eq] at heq
  have hb' := mul_le_abs (-β) (2 ^ L)
  rw [Int.natAbs_neg, Int.neg_mul] at hb'
  have hg' := mul_le_abs (-γ) L
  rw [Int.natAbs_neg, Int.neg_mul] at hg'
  have hd' : -δ ≤ (δ.natAbs : Int) := by have := @Int.le_natAbs (-δ); rwa [Int.natAbs_neg] at this
  generalize β.natAbs = B at hb' hL
  generalize γ.natAbs = G at hg' hL
  generalize δ.natAbs = D at hd' hL
  generalize β * ((2 ^ L : Nat) : Int) = bP at hb' heq
  generalize γ * (L : Int) = gL at hg' heq
  have hαX : (n + 1) * (L * 2 ^ L) ≤ α * (L * 2 ^ L) := Nat.mul_le_mul_right _ (by omega)
  have hev := ev_lt (B + n) (G + 1) D L (by omega)
  have e1 : (n * L + n) * 2 ^ L = n * (L * 2 ^ L) + n * 2 ^ L := by grind
  have e2 : (n + 1) * (L * 2 ^ L) = n * (L * 2 ^ L) + L * 2 ^ L := by grind
  have e3 : (B + n) * 2 ^ L = B * 2 ^ L + n * 2 ^ L := by grind
  have e4 : (G + 1) * L = G * L + L := by grind
  omega

/-- Odd `n ≥ 3`: every law that holds infinitely often has `α = n - 1`. -/
theorem lawIO_odd (n α : Nat) (hn : 3 ≤ n) (hodd : n % 2 = 1) (hio : LawIO n α) : α = n - 1 := by
  obtain ⟨β, γ, δ, hinf⟩ := hio
  obtain ⟨L, hL, hlaw⟩ := hinf (9 * (β.natAbs + γ.natAbs + δ.natAbs + n) + 40)
  obtain ⟨hup, h2, M2, t2, hh2, heq⟩ := hlaw
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
  have hlad := Solved.oddLadder_halts_L j L (by omega) (by omega)
  have ht1 := hup (by omega) (Solved.oddLadder j) _ hlad
  have ht2 := ChampStab.t4L (2 * j + 1) L h2 hodd (by omega) M2 t2 hh2
  rw [law_eq] at ht1 heq
  have hb := mul_le_abs β (2 ^ L)
  have hb' := mul_le_abs (-β) (2 ^ L)
  rw [Int.natAbs_neg, Int.neg_mul] at hb'
  have hg := mul_le_abs γ L
  have hg' := mul_le_abs (-γ) L
  rw [Int.natAbs_neg, Int.neg_mul] at hg'
  have hd : δ ≤ (δ.natAbs : Int) := Int.le_natAbs
  have hd' : -δ ≤ (δ.natAbs : Int) := by have := @Int.le_natAbs (-δ); rwa [Int.natAbs_neg] at this
  have hLP2 : L ≤ 2 ^ L := Nat.le_of_lt Nat.lt_two_pow_self
  generalize β.natAbs = B at hb hb' hL
  generalize γ.natAbs = G at hg hg' hL
  generalize δ.natAbs = D at hd hd' hL
  generalize β * ((2 ^ L : Nat) : Int) = bP at hb hb' ht1 heq
  generalize γ * (L : Int) = gL at hg hg' ht1 heq
  rcases Nat.lt_or_ge α (2 * j) with hα | hα
  · exfalso
    have hαX : α * (L * 2 ^ L) + L * 2 ^ L ≤ 2 * j * (L * 2 ^ L) := by
      have := Nat.mul_le_mul_right (L * 2 ^ L) (show α + 1 ≤ 2 * j by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have hev := ev_lt B G (D + 2) L (by omega)
    have e1 : (2 * j * (L + 1) + 2) * 2 ^ L = 2 * j * (L * 2 ^ L) + 2 * j * 2 ^ L + 2 * 2 ^ L := by grind
    omega
  · rcases Nat.lt_or_ge α (2 * j + 1) with hα' | hα'
    · omega
    · exfalso
      have hαX : (2 * j + 1) * (L * 2 ^ L) ≤ α * (L * 2 ^ L) := Nat.mul_le_mul_right _ hα'
      have hev := ev_lt (4 * B + 8 * j + 2) (4 * G) (4 * D + 4) L (by omega)
      have e1 : ((4 * (2 * j + 1) - 1) * L + 4 * (2 * j + 1) - 2) * 2 ^ L =
          8 * (j * (L * 2 ^ L)) + 3 * (L * 2 ^ L) + 8 * (j * 2 ^ L) + 2 * 2 ^ L := by
        rw [show 4 * (2 * j + 1) - 1 = 8 * j + 3 by omega,
          show (8 * j + 3) * L + 4 * (2 * j + 1) - 2 = (8 * j + 3) * L + (8 * j + 2) by omega]
        grind
      have e2 : (2 * j + 1) * (L * 2 ^ L) = 2 * (j * (L * 2 ^ L)) + L * 2 ^ L := by grind
      have e3 : (4 * B + 8 * j + 2) * 2 ^ L = 4 * (B * 2 ^ L) + 8 * (j * 2 ^ L) + 2 * 2 ^ L := by grind
      have e4 : 4 * G * L = 4 * (G * L) := by grind
      omega

theorem champAlpha_le (n α : Nat) (h : ChampAlpha n α) : α ≤ n := lawIO_le n α h.1

theorem champAlpha_unique (n α α' : Nat) (h : ChampAlpha n α) (h' : ChampAlpha n α') : α = α' :=
  Nat.le_antisymm (h'.2 α h.1) (h.2 α' h'.1)

theorem champAlpha_odd (n α : Nat) (hn : 3 ≤ n) (hodd : n % 2 = 1) (h : ChampAlpha n α) : α = n - 1 :=
  lawIO_odd n α hn hodd h.1

theorem champAlpha_odd3 (α : Nat) (h : ChampAlpha 3 α) : α = 2 := champAlpha_odd 3 α (by omega) rfl h

theorem not_champAlpha_zero (α : Nat) : ¬ ChampAlpha 0 α := by
  intro ⟨⟨β, γ, δ, hinf⟩, _⟩
  obtain ⟨L, _, _, h0, _⟩ := hinf 0
  exact absurd h0 (by decide)

/-- Shape H2 of the coordinator's reduction: rows 1..3 have α ≤ 3. -/
theorem H2 : ∀ n α, 1 ≤ n → n ≤ 3 → ChampAlpha n α → α ≤ 3 :=
  fun n α _ hn3 h => Nat.le_trans (champAlpha_le n α h) hn3

/-- Odd half of H1: for odd `n ≥ 4`, `ChampAlpha n α` is false (so `↔ n % 2 = 0 ∧ α = n` holds on odd rows). -/
theorem H1_odd : ∀ n α, 4 ≤ n → n % 2 = 1 → (ChampAlpha n α ↔ n % 2 = 0 ∧ α = n) := by
  intro n α hn hodd
  constructor
  · intro h; exact absurd h (not_champAlpha_odd n α (by omega) hodd)
  · intro ⟨h0, _⟩; omega

end DLBAParity.ChampT5
