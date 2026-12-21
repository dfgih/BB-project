import DLBAParity.Lemmas
import DLBAProofs.InteriorHaltsShorter
import DLBAProofs.StabT4

/-!
# `BB_DLBA(n, 2)` for even `n ≥ 8`

`T6.t6`: for even `n ≥ 8`, `BB_DLBA(n,2) = (n*n+n-4)*2^n + 2*n + 3` (upper bound: `Stab.t2`, `Stab.t5_even`,
`Stab.t4_bb`; lower bound: the machine `evenFam k`, `n = 2k+4`, of `InteriorHaltsShorter`).
In particular it is odd (`T6.t6_odd`).
-/
/-!
# T6 assembly: BB_DLBA(n,2) = (n^2+n-4)*2^n + 2n + 3 for even n >= 8, from the hypothesis `T4Uniform`.
Upper bound: T2 (Stab.t2) + T5 (Stab.t5_even) + hypothesis T4. Lower bound: evenFam k, n = 2k+4.
-/
namespace T6
open DLBAParity DLBAParity.EvenFam Stab

/-- Hypothesis = Stab.t4_bb (lean_t4/T4/Main.lean), quantified over n. -/
def T4Uniform : Prop :=
  ∀ (n : Nat) (h : 0 < n) (_ : 3 ≤ n) (M : Machine n) (_ : Balanced M)
    (_ : ∀ s, s < n → Pure M s) (t : Nat), HaltsAt M (bbStart n h) t →
    t ≤ (n * n + n - 4) * 2 ^ n + 2 * n + 3

theorem upper (t4 : T4Uniform) (n : Nat) (h : 0 < n) (hn : 8 ≤ n) (hev : n % 2 = 0)
    (M : Machine n) (t : Nat) (hh : HaltsAt M (bbStart n h) t) :
    t ≤ (n * n + n - 4) * 2 ^ n + 2 * n + 3 := by
  have e4 : n * n + n - 4 + 4 = n * n + n := by
    have := Nat.mul_le_mul hn hn; omega
  by_cases hb : Balanced M
  · by_cases hp : ∀ s, s < n → Pure M s
    · exact t4 n h (by omega) M hb hp t hh
    · have hi : ∃ s, s < n ∧ ¬ Pure M s := by
        refine Classical.byContradiction fun hc => hp fun s hs =>
          Classical.byContradiction fun hn' => hc ⟨s, hs, hn'⟩
      have h5 := t5_even n h (by omega) hev M t hb hi hh
      have k1 : (2 * n * n + n) * 2 ^ n ≤ (2 * (n * n + n - 4)) * 2 ^ n :=
        Nat.mul_le_mul_right _ (by have := Nat.mul_assoc 2 n n; omega)
      rw [Nat.mul_assoc 2 (n * n + n - 4)] at k1
      generalize (2 * n * n + n) * 2 ^ n = X at h5 k1
      generalize (n * n + n - 4) * 2 ^ n = Y at k1 ⊢
      omega
  · have h2 := t2 n h M t hb hh
    have k : (n * n + 1) * 2 ^ n ≤ (n * n + n - 4) * 2 ^ n :=
      Nat.mul_le_mul_right _ (by omega)
    generalize (n * n + 1) * 2 ^ n = X at h2 k
    generalize (n * n + n - 4) * 2 ^ n = Y at h2 k ⊢
    omega

/-- Lower bound: E_k (n = 2k+4) halts at the value. -/
theorem lower (k : Nat) (h : 0 < 2 * k + 4) :
    HaltsAt (evenFam k) (bbStart (2 * k + 4) h)
      (((2 * k + 4) * (2 * k + 4) + (2 * k + 4) - 4) * 2 ^ (2 * k + 4) + 2 * (2 * k + 4) + 3) := by
  have := evenFam_halts k (2 * k + 4) (by omega)
  have e : ((2 * k + 4) * (2 * k + 4) + 2 * k) * 2 ^ (2 * k + 4) + 2 * (2 * k + 4) + 3
      = ((2 * k + 4) * (2 * k + 4) + (2 * k + 4) - 4) * 2 ^ (2 * k + 4) + 2 * (2 * k + 4) + 3 := by
    have : (2 * k + 4) * (2 * k + 4) + (2 * k + 4) - 4 = (2 * k + 4) * (2 * k + 4) + 2 * k := by omega
    rw [this]
  rw [← e]; exact this

/-- **T6.** For even n >= 8 (hypothesis T4): BB_DLBA(n,2) = (n^2+n-4)2^n + 2n + 3. -/
theorem t6 (t4 : T4Uniform) (n : Nat) (hn : 8 ≤ n) (hev : n % 2 = 0) :
    IsBB n ((n * n + n - 4) * 2 ^ n + 2 * n + 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 4 := ⟨(n - 4) / 2, by omega⟩
  have h : 0 < 2 * k + 4 := by omega
  exact ⟨h, ⟨evenFam k, lower k h⟩, fun M t hh => upper t4 _ h hn hev M t hh⟩

/-- DP-011 style: the value is odd, hence BB(n) is odd for every even n >= 8 (given T4). -/
theorem t6_odd (t4 : T4Uniform) (n : Nat) (hn : 8 ≤ n) (hev : n % 2 = 0) : BBOdd n := by
  refine ⟨_, t6 t4 n hn hev, ?_⟩
  have : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  rw [this]
  generalize 2 ^ (n - 1) = u
  have : (n * n + n - 4) * (2 * u) = 2 * ((n * n + n - 4) * u) := by
    rw [Nat.mul_left_comm]
  rw [this]
  omega
end T6

namespace T6
open DLBAParity Stab

/-- `T4Uniform` holds: it is `Stab.t4_bb`. -/
theorem t4_holds : T4Uniform := fun n h hn M hb hp t hh => Stab.t4_bb n h hn M hb hp t hh

/-- `BB_DLBA(n, 2)` is odd for every even `n ≥ 8`. -/
theorem even_odd (n : Nat) (hn : 8 ≤ n) (hev : n % 2 = 0) : BBOdd n := t6_odd t4_holds n hn hev

end T6
