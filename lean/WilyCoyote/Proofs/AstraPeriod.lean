import WilyCoyote.Proofs.AstraBlock
import WilyCoyote.Proofs.AstraLow
/-!
# Ported from GPT-6.3 Astra, "Wily Coyote: an explicit window for the first signal"
(busy-beaver-results-2026-12-13, auxiliary/wily/Period.lean). Unchanged except for
import paths, removed `#print axioms` lines and `Nat.strongRecOn` for Lean 4.36.
-/
namespace WilyCoyote.Review
open Sym Targets

def Period (k p : Nat) := ∀ n, p ≤ n+4 →
  signal k (n+p) = signal k n ∧
  ∀ j, 3 ≤ j → j < k → value j (n+p) = value j n

theorem liftPeriod (k p : Nat) (hk : 3 ≤ k) (hp : 4 ≤ p) (ih : Period k p) :
    Period (k+1) (p*2) := by
  intro n hn
  have h0 := ih n (by omega)
  have h1 := ih (n+p) (by omega)
  have h2 : signal k (n+p*2) = signal k n := by
    rw [show n+p*2 = n+p+p by omega]
    exact h1.1.trans h0.1
  have hVal : ∀ j, 3 ≤ j → j < k+1 → value j (n+p*2) = value j n := by
    intro j hj hjk
    rw [show n+p*2 = n+p+p by omega]
    by_cases e : j = k
    · subst j
      rw [valueLaw k _ hk,valueLaw k n hk]
      exact valueDouble (t:=p-4) (p:=p) (fun m hm => (ih m (by omega)).1) n (by omega)
    · exact (h1.2 j hj (by omega)).trans (h0.2 j hj (by omega))
  have gate : (k+1 < (cellIter (n+p*2)).length+4) ↔ (k+1 < (cellIter n).length+4) := by
    by_cases h : 6 ≤ k
    · have e := hVal (k-3) (by omega) (by omega)
      unfold value at e
      have hp' := present (cellGood (n+p*2)).1 (k-3)
      rw [e,←present (cellGood n).1 (k-3)] at hp'
      omega
    · have h3 := (cellGood n).2
      have h4 := (cellGood (n+p*2)).2
      omega
  refine ⟨?_,hVal⟩
  rw [guarded k _ hk,guarded k n hk]
  by_cases hvis : k+1 < (cellIter n).length + 4
  · rw [if_pos (gate.mpr hvis), if_pos hvis]
    unfold cellOut
    simp only [←valueLaw k _ hk, hVal k hk (by omega), h2]
  · rw [if_neg (fun h => hvis (gate.mp h)), if_neg hvis]

theorem explicitPeriod (i : Nat) : Period (3+i) (2^(i+2)) := by
  induction i with
  | zero =>
    intro n _
    exact ⟨lowPeriod 3 n (by decide),fun j a b => by omega⟩
  | succ i ih =>
    rw [Nat.pow_succ]
    have hpow (j : Nat) : 4 ≤ 2^(j+2) := by
      induction j with
      | zero => decide
      | succ j hj => rw [Nat.pow_succ]; omega
    exact liftPeriod (3+i) (2^(i+2)) (by omega) (hpow i) ih

theorem signalPeriodicProof : SignalPeriodic := by
  intro k
  by_cases h : k ≤ 3
  · exact ⟨0,2,fun n _ => lowPeriod k n h⟩
  · let i := k-3
    have H : Period k (2^(i+2)) := (show 3+i = k by omega) ▸ explicitPeriod i
    exact ⟨2^(i+2)-4,i+2,fun n hn => (H n (by omega)).1⟩
theorem firstTimeBound (k n : Nat) (hk : 3 ≤ k)
    (prior : ∀ m < n, signal k m = .none) (hit : signal k n ≠ .none) : n+4 < 2^k := by
  let i := k-3
  let p := 2^(i+2)
  have e : 3+i = k := by omega
  have h : Period k p := e ▸ explicitPeriod i
  have kp : 2^k = p*2 := by
    rw [← e,show 3+i=i+2+1 by omega,Nat.pow_succ]
  by_cases hh : n+4 < 2^k
  · exact hh
  · have hp4 : 4 ≤ p := by
      show 4 ≤ 2^(i+2)
      rw [Nat.pow_succ,Nat.pow_succ]
      have hi : 0 < 2^i := Nat.pow_pos (by decide)
      omega
    have hs := (h (n-p) (by omega)).1
    rw [show n-p+p=n by omega,prior (n-p) (by omega)] at hs
    exact (hit hs).elim

theorem boundedSafety : CellsSafe ↔
    ∀ k n, 3 ≤ k → n+4 < 2^k → (∀ m < n, signal k m = .none) → signal k n ≠ .arrive 2 := by
  constructor
  · exact fun H k n hk _ => H k n hk
  · intro H k n hk prior bad
    have hit : signal k n ≠ .none := by rw [bad]; intro e; cases e
    exact H k n hk (firstTimeBound k n hk prior hit) prior bad
end WilyCoyote.Review
