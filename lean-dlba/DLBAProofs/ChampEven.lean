import DLBAProofs.ChampT4L34
import DLBAProofs.ChampT5
import DLBAProofs.InteriorHaltsShorter

/-!
# Item 4: the even rows of `ChampAlpha` (even `n ≥ 4`: `ChampAlpha n α ↔ α = n`)

* `even_upper`  : even `n ≥ 4`, `L ≥ 8`: every halting run from `bbStartL n L` has `t ≤ (nL+n-4)·2^L + 2L + 3`
                  (unbalanced: `t2L`; balanced impure: `t5_genL` + `sumW_ge2`; RC: `t4_bbL`, T4 on tape L).
* `even_law`    : `ChampLawAt n L n (n-4) 2 3` for every even `n ≥ 4` and every `L ≥ 8`
                  (lower bound: the Lean-checked even family `EvenFam.evenFam_halts`).
* `lawIO_even`  : `LawIO n n`.   `H1_even`, and `H1` (both parities, with `ChampT5.H1_odd`).
-/
namespace DLBAParity.ChampEven
open DLBAParity ChampStab DP017

/-- Arithmetic, unbalanced case. -/
theorem arith_unbal (m k v t : Nat)
    (h : t + v ≤ ((m + 4 - 1) * (k + 8) + (m + 4) + 2) * v + (k + 8) - 1) :
    t ≤ ((m + 4) * (k + 8) + (m + 4) - 4) * v + 2 * (k + 8) + 3 := by
  have e1 : ((m + 4 - 1) * (k + 8) + (m + 4) + 2) * v = m * k * v + 3 * (k * v) + 9 * (m * v) + 30 * v := by
    rw [show m + 4 - 1 = m + 3 by omega]; grind
  have e2 : ((m + 4) * (k + 8) + (m + 4) - 4) * v = m * k * v + 4 * (k * v) + 9 * (m * v) + 32 * v := by
    rw [show (m + 4) * (k + 8) + (m + 4) - 4 = m * k + 4 * k + 9 * m + 32 by grind]; grind
  omega

/-- Arithmetic, balanced impure case (`v = 2^L = 4u`, `L = k + 8`, `W ≥ 2`). -/
theorem arith_imp (m k u W t : Nat) (hW : 2 ≤ W)
    (h : t + 4 * u + (k + 8 - 2) * u * W ≤ (m + 4) * (k + 8 + 1) * (4 * u) + 1) :
    t ≤ ((m + 4) * (k + 8) + (m + 4) - 4) * (4 * u) + 2 * (k + 8) + 3 := by
  have k1 : (k + 6) * u * 2 ≤ (k + 6) * u * W := Nat.mul_le_mul_left _ hW
  rw [show k + 8 - 2 = k + 6 by omega] at h
  have e1 : (m + 4) * (k + 8 + 1) * (4 * u) = 4 * (m * k * u) + 16 * (k * u) + 36 * (m * u) + 144 * u := by grind
  have e2 : ((m + 4) * (k + 8) + (m + 4) - 4) * (4 * u) = 4 * (m * k * u) + 16 * (k * u) + 36 * (m * u) + 128 * u := by
    rw [show (m + 4) * (k + 8) + (m + 4) - 4 = m * k + 4 * k + 9 * m + 32 by grind]; grind
  have e3 : (k + 6) * u * 2 = 2 * (k * u) + 12 * u := by grind
  omega

/-- **Upper bound, even rows.** Even `n ≥ 4`, `L ≥ 8`: `BB(n, L) ≤ (nL + n - 4)·2^L + 2L + 3`. -/
theorem even_upper (n L : Nat) (h : 0 < n) (hn4 : 4 ≤ n) (hev : n % 2 = 0) (hL : 8 ≤ L)
    (M : Machine n) (t : Nat) (hh : HaltsAt M (bbStartL n L h) t) :
    t ≤ (n * L + n - 4) * 2 ^ L + 2 * L + 3 := by
  by_cases hbal : Balanced M
  · by_cases himp : ∃ s, s < n ∧ ¬ Pure M s
    · have hg := t5_genL n L h (by omega) M t hbal hh
      obtain ⟨s0, hs0, hns⟩ := himp
      have hW : 2 ≤ sumTo (Wq M) n :=
        sumW_ge2 (pr (sigR M)) (pr (sigL M)) n (fun s _ => pr_le _ s) (fun s _ => pr_le _ s)
          (by rw [sum_pr]; exact hbal.1) (by rw [sum_pr]; exact hbal.2) hev s0 hs0 hns
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      obtain ⟨k, rfl⟩ : ∃ k, L = k + 8 := ⟨L - 8, by omega⟩
      have hv : 2 ^ (k + 8) = 4 * 2 ^ (k + 8 - 2) := by
        rw [show k + 8 = (k + 8 - 2) + 2 by omega, Nat.pow_add]; simp only [Nat.add_sub_cancel]; omega
      rw [hv] at hg ⊢
      generalize 2 ^ (k + 8 - 2) = u at hg ⊢
      generalize sumTo (Wq M) (m + 4) = W at hg hW
      exact arith_imp m k u W t hW hg
    · have hpure : ∀ s, s < n → Pure M s := by
        intro s hs; exact Classical.byContradiction (fun hc => himp ⟨s, hs, hc⟩)
      exact t4_bbL n L h (by omega) hn4 M hbal hpure t hh
  · have h2 := t2L n L h (by omega) M t hbal hh
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, L = k + 8 := ⟨L - 8, by omega⟩
    generalize 2 ^ (k + 8) = v at h2 ⊢
    exact arith_unbal m k v t h2

/-- The law's value is the Nat expression. -/
theorem law_val (n L : Nat) (hn4 : 4 ≤ n) :
    lawValue n ((n : Int) - 4) 2 3 L = (((n * L + n - 4) * 2 ^ L + 2 * L + 3 : Nat) : Int) := by
  rw [ChampT5.law_eq]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  generalize 2 ^ L = v
  have e1 : ((m + 4) * L + (m + 4) - 4) * v = (m + 4) * (L * v) + m * v := by
    rw [show (m + 4) * L + (m + 4) - 4 = (m + 4) * L + m by omega]; grind
  rw [e1]
  have e2 : (((m + 4 : Nat) : Int) - 4) * (v : Int) = ((m * v : Nat) : Int) := by
    rw [Int.natCast_mul]; congr 1; omega
  rw [e2]
  simp only [Int.natCast_add, Int.natCast_mul]
  omega

/-- **The even law.** Even `n ≥ 4`, every `L ≥ 8`: `BB(n, L) = (nL + n - 4)·2^L + 2L + 3`. -/
theorem even_law (n L : Nat) (hn4 : 4 ≤ n) (hev : n % 2 = 0) (hL : 8 ≤ L) :
    ChampLawAt n L n ((n : Int) - 4) 2 3 := by
  refine ⟨?_, ?_⟩
  · intro h M t hh
    rw [law_val n L hn4]
    exact Int.ofNat_le.mpr (even_upper n L h hn4 hev hL M t hh)
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 4 := ⟨(n - 4) / 2, by omega⟩
    refine ⟨by omega, EvenFam.evenFam k, _, EvenFam.evenFam_halts k L (by omega), ?_⟩
    rw [law_val _ L hn4]
    congr 2

theorem lawIO_even (n : Nat) (hn4 : 4 ≤ n) (hev : n % 2 = 0) : ChampT5.LawIO n n :=
  ⟨(n : Int) - 4, 2, 3, fun N => ⟨N + 8, by omega, even_law n (N + 8) hn4 hev (by omega)⟩⟩

/-- **H1, even half.** -/
theorem H1_even : ∀ n α, 4 ≤ n → n % 2 = 0 → (ChampAlpha n α ↔ α = n) := by
  intro n α hn4 hev
  constructor
  · intro h
    have h1 := ChampT5.champAlpha_le n α h
    have h2 := h.2 n (lawIO_even n hn4 hev)
    omega
  · intro e; subst e
    exact ⟨lawIO_even α hn4 hev, fun α' h' => ChampT5.lawIO_le α α' h'⟩

/-- **H1** (both parities), the shape needed by `DLBAParity.Dec.dp031_of` / `dp036_of`. -/
theorem H1 : ∀ n α, 4 ≤ n → (ChampAlpha n α ↔ n % 2 = 0 ∧ α = n) := by
  intro n α hn4
  rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
  · rw [H1_even n α hn4 hev]; constructor
    · intro e; exact ⟨hev, e⟩
    · intro e; exact e.2
  · exact ChampT5.H1_odd n α hn4 hodd

end DLBAParity.ChampEven
