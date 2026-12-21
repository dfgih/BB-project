import DLBAParity.Lemmas

/-!
# DP-019 `OddFromEndMarkers`

Head parity and the two "champions halt at an even cell" facts give `AlwaysOdd`.

Take the busy beaver value `v` for `n` states, and a machine `M` that halts after `v`
steps, with the head on cell `p`. The head never leaves cells `0 … n + 1`, so there are
three cases.

* `1 ≤ p ≤ n`: by `InteriorHaltsShorter` some machine halts later than `v`,
  contradicting that `v` is the maximum.
* `p = n + 1` and `n` even: the same, with `RightEndEvenShorter`.
* Otherwise `p = 0`, or `p = n + 1` with `n` odd. In both cases `p` is even, so by
  `HeadParity` the time `v` is odd.

Statement and machine model: opfromthestart's DLBA parity question
(https://github.com/gamer6969795/BB-project, project "DLBA parity").
-/
namespace DLBAParity.Solved
open DLBAParity

/-- One step keeps the length of the tape, and keeps the head on cells `0 … length + 1`. -/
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

theorem OddFromEndMarkers : Targets.OddFromEndMarkers := by
  intro hHP hInt hRight hBB n hn
  obtain ⟨v, hv⟩ := hBB n hn
  refine ⟨v, hv, ?_⟩
  obtain ⟨h, ⟨M, hM⟩, hmax⟩ := hv
  obtain ⟨c', hrun, hstep⟩ := hM
  have hpar := hHP n h M v c' hrun
  have hinv := oem_run_inv M v (bbStart n h) c' hrun
  have hlen : c'.tape.length = n := by
    have := hinv.1
    simpa [bbStart] using this
  have hhead : c'.head ≤ n + 1 := by
    have h2 := hinv.2 (by simp [bbStart])
    omega
  have hcell : HaltsAtCell M (bbStart n h) v c'.head := ⟨c', hrun, hstep, rfl⟩
  by_cases h0 : c'.head = 0
  · omega
  · by_cases hint : c'.head ≤ n
    · obtain ⟨M', t', hM', hlt⟩ := hInt n h M v c'.head hcell (by omega) hint
      have := hmax M' t' hM'
      omega
    · have hp : c'.head = n + 1 := by omega
      by_cases hev : n % 2 = 0
      · have hcell' : HaltsAtCell M (bbStart n h) v (n + 1) := hp ▸ hcell
        obtain ⟨M', t', hM', hlt⟩ := hRight n h M v hev hcell'
        have := hmax M' t' hM'
        omega
      · omega

end DLBAParity.Solved
