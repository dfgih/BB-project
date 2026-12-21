import WilyCoyote.Proofs.AstraIncoming
/-!
# Ported from GPT-6.3 Astra, "Wily Coyote: an explicit window for the first signal"
(busy-beaver-results-2026-12-13, auxiliary/wily/Low.lean). Unchanged except for
import paths, removed `#print axioms` lines and `Nat.strongRecOn` for Lean 4.36.
-/
namespace WilyCoyote.Review
open Sym Targets
def third (b c : Sym) := if b = s1 then flipSym c else c

theorem lowStep {b c : Sym} {t : List Sym} {n : Nat} (h : cellIter n = s1::b::c::t) :
    ∃ t', cellIter (n+1) = s1 :: flipSym b :: third b c :: t' := by
  have h' := (cellGood n).1
  rw [h] at h'
  have hb := h' b (by simp)
  have hc := h' c (by simp)
  change ∃ t', cStep (out (.arrive 0) (cellIter n)) = _
  rw [h,outCons (show s1 ≠ s0 by decide),outCons hb,outCons hc]
  cases b <;> cases c <;> first | contradiction | exact ⟨_,rfl⟩

theorem lowExist (n : Nat) : ∃ b c t, cellIter n = s1::b::c::t := by
  induction n with
  | zero => exact ⟨s2,s2,[],rfl⟩
  | succ n ih =>
    obtain ⟨b,c,t,h⟩ := ih
    exact ⟨_,_,lowStep h⟩

theorem lowPeriod (k n : Nat) (hk : k ≤ 3) : signal k (n+4) = signal k n := by
  obtain ⟨b,c,t,h⟩ := lowExist n
  have ht := (cellGood n).1
  rw [h] at ht
  have hb := ht b (by simp)
  obtain ⟨_,h1⟩ := lowStep h
  obtain ⟨_,h2⟩ := lowStep h1
  obtain ⟨_,h3⟩ := lowStep h2
  obtain ⟨u,h4⟩ := lowStep h3
  have e : ∀ b c : Sym, b ≠ s0 →
      third (flipSym (flipSym (flipSym b))) (third (flipSym (flipSym b)) (third (flipSym b) (third b c))) = c := by
    intro a v ha
    cases a <;> cases v <;> first | exact (ha rfl).elim | rfl
  have e2 : ∀ z, flipSym (flipSym (flipSym (flipSym z))) = z := by intro z; cases z <;> rfl
  rw [e b c hb,e2] at h4
  have h4' : cellIter (n+4) = s1::b::c::u := h4
  unfold signal
  rw [h4',h]
  match k with
  | 0 | 1 | 2 => rfl
  | 3 => cases u <;> cases t <;> rfl
  | j+4 => omega

theorem present {w : List Sym} (hw : clean w) (i : Nat) : i < w.length ↔ w.getD i s0 ≠ s0 := by
  induction w generalizing i with
  | nil => cases i <;> simp [List.getD]
  | cons a t ih =>
    cases i with
    | zero => exact iff_of_true (by simp) (hw a (by simp))
    | succ i =>
      have ht : clean t := fun z h => hw z (by simp [h])
      exact Nat.succ_lt_succ_iff.trans (ih ht i)

end WilyCoyote.Review
