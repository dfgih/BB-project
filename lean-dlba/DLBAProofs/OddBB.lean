import DLBAParity.Lemmas
import DLBAParity.Targets
import DLBAProofs.HaltBound
import DLBAProofs.HeadParity
import DLBAProofs.InteriorHaltsShorter

/-!
# `BB_DLBA(n, 2)` is odd for every odd `n`

* `OddBB.bbExists_core`: `BB_DLBA(n, 2)` exists for `n ≥ 1` (from `HaltBound`, self-contained).
* `OddBB.bbOdd_of_odd`: for odd `n`, the busy beaver value is odd. A halt on the left marker happens at an odd time
  (`HeadParity`); a halt on a work cell is shorter than the odd sweep ladder (`DP017.interior_shorter_odd`);
  a halt on the right marker, at cell `n + 1`, has the parity of `n`, i.e. odd.
Written by Claude (Anthropic) agents for a user, see the pull request.
-/

namespace OddBB
open DLBAParity

theorem exists_max (P : Nat → Prop) (hP0 : P 0) : ∀ B, (∀ t, P t → t ≤ B) → ∃ v, P v ∧ ∀ t, P t → t ≤ v
  | 0, hb => ⟨0, hP0, hb⟩
  | B + 1, hb => by
    classical
    by_cases hB : P (B + 1)
    · exact ⟨B + 1, hB, hb⟩
    · apply exists_max P hP0 B
      intro t ht
      have := hb t ht
      have hne : t ≠ B + 1 := fun e => hB (e ▸ ht)
      omega

/-- The busy beaver value exists for every `n ≥ 1`. -/
theorem bbExists_core (n : Nat) (hn : 1 ≤ n) : ∃ v, IsBB n v := by
  have h : 0 < n := hn
  let P : Nat → Prop := fun t => ∃ M : Machine n, HaltsAt M (bbStart n h) t
  have hP0 : P 0 := ⟨⟨fun _ _ => none⟩, bbStart n h, rfl, by simp [step]⟩
  obtain ⟨v, hv, hmax⟩ := exists_max P hP0 (n * (n + 2) * 2 ^ n) (fun t ⟨M, hM⟩ =>
    Nat.le_of_lt (DLBAParity.Solved.HaltBound n h M t hM))
  exact ⟨v, h, hv, fun M t hM => hmax t ⟨M, hM⟩⟩

theorem oem_step_inv {q : Nat} (M : Machine q) (c c' : Config q)
    (hs : step M c = some c') :
    c'.tape.length = c.tape.length ∧
      (c.head ≤ c.tape.length + 1 → c'.head ≤ c'.tape.length + 1) := by
  unfold step at hs
  rcases hδ : M.δ c.state (read c) with _ | ⟨q', s, d⟩
  · rw [hδ] at hs
    simp at hs
  · rw [hδ] at hs
    simp only at hs
    generalize hrd : DLBAParity.read c = r at hs
    cases r <;> cases s <;> cases d <;> simp at hs
    all_goals
      obtain ⟨hc, rfl⟩ := hs
      simp [List.length_set]
      try omega

/-- A run keeps the length of the tape, and keeps the head on cells `0 … length + 1`. -/
theorem oem_run_inv {q : Nat} (M : Machine q) :
    ∀ (t : Nat) (c c' : Config q), run M t c = some c' →
      c'.tape.length = c.tape.length ∧
        (c.head ≤ c.tape.length + 1 → c'.head ≤ c'.tape.length + 1)
  | 0, c, c', h => by
    simp only [run, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun hh => hh⟩
  | t + 1, c, c', h => by
    simp only [run] at h
    rcases hs : step M c with _ | c1
    · rw [hs] at h
      simp at h
    · rw [hs] at h
      simp only [Option.bind_some] at h
      have h1 := oem_step_inv M c c1 hs
      have h2 := oem_run_inv M t c1 c' h
      exact ⟨h2.1.trans h1.1, fun hh => h2.2 (h1.2 hh)⟩


/-- For every odd n, BB_DLBA(n, 2) is odd (AlwaysOdd restricted to odd n). -/
theorem bbOdd_of_odd (n : Nat) (hn : 1 ≤ n) (hodd : n % 2 = 1) : BBOdd n := by
  obtain ⟨v, hv⟩ := bbExists_core n hn
  refine ⟨v, hv, ?_⟩
  obtain ⟨h, ⟨M, hM⟩, hmax⟩ := hv
  obtain ⟨c', hrun, hstep⟩ := hM
  have hpar := DLBAParity.Solved.HeadParity n h M v c' hrun
  have hinv := oem_run_inv M v (bbStart n h) c' hrun
  have hlen : c'.tape.length = n := by simpa [bbStart] using hinv.1
  have hhead : c'.head ≤ n + 1 := by
    have h2 := hinv.2 (by simp [bbStart])
    omega
  have hcell : HaltsAtCell M (bbStart n h) v c'.head := ⟨c', hrun, hstep, rfl⟩
  by_cases h0 : c'.head = 0
  · omega
  · by_cases hint : c'.head ≤ n
    · obtain ⟨M', t', hM', hlt⟩ := DP017.interior_shorter_odd n h hodd M v c'.head hcell (by omega) hint
      have := hmax M' t' hM'
      omega
    · omega


end OddBB
