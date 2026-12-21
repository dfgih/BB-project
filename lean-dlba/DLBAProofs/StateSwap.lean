import DLBAParity.Lemmas
/-!
# DP-020 `StateSwap`

Swapping two states other than the start state does not change when a machine halts from
the busy beaver start.

Proof. Swapping the state name in a configuration is a bijection of configurations that
commutes with the step: `step (swapState i j M) c` is `step M (swap c)`, swapped back. By
induction the same holds for any number of steps. The start state is neither `i` nor `j`,
so the start configuration is its own swap, and the two machines halt at the same times.

The model is `DLBAParity/Machine.lean` of the OpenBeaver library; the question comes from
opfromthestart (https://github.com/gamer6969795/BB-project).
-/
namespace DLBAParity.Solved
open DLBAParity

/-- Exchange the states `i` and `j`. -/
def ssw {n : Nat} (i j x : Fin n) : Fin n :=
  if x = i then j else if x = j then i else x

theorem ssw_ssw {n : Nat} (i j x : Fin n) : ssw i j (ssw i j x) = x := by
  unfold ssw
  by_cases h1 : x = i <;> by_cases h2 : x = j <;> by_cases h3 : i = j <;> simp_all

/-- A configuration with the states `i` and `j` exchanged. -/
def ssc {n : Nat} (i j : Fin n) (c : Config n) : Config n :=
  ⟨ssw i j c.state, c.head, c.tape⟩

theorem ssc_ssc {n : Nat} (i j : Fin n) (c : Config n) : ssc i j (ssc i j c) = c := by
  rcases c with ⟨s, hd, tp⟩
  simp [ssc, ssw_ssw]

theorem step_swap {n : Nat} (M : Machine n) (i j : Fin n) (c : Config n) :
    step (swapState i j M) c = (step M (ssc i j c)).map (ssc i j) := by
  have e1 : (swapState i j M).δ c.state (read c) =
      (M.δ (ssw i j c.state) (read c)).map (fun e => (ssw i j e.1, e.2.1, e.2.2)) := rfl
  have e2 : read (ssc i j c) = read c := rfl
  unfold step
  rw [e1]
  have e3 : (ssc i j c).state = ssw i j c.state := rfl
  have e4 : (ssc i j c).head = c.head := rfl
  have e5 : (ssc i j c).tape = c.tape := rfl
  rw [e2, e3, e4, e5]
  rcases hδ : M.δ (ssw i j c.state) (read c) with _ | ⟨q', s, d⟩
  · simp
  · simp only [Option.map_some]
    split
    all_goals first | rfl | (split <;> simp [ssc])

theorem run_swap {n : Nat} (M : Machine n) (i j : Fin n) :
    ∀ (t : Nat) (c : Config n),
      run (swapState i j M) t c = (run M t (ssc i j c)).map (ssc i j) := by
  intro t
  induction t with
  | zero => intro c; simp [run, ssc_ssc]
  | succ t ih =>
    intro c
    change (step (swapState i j M) c).bind (run (swapState i j M) t) =
      ((step M (ssc i j c)).bind (run M t)).map (ssc i j)
    rw [step_swap]
    cases hs : step M (ssc i j c) with
    | none => simp
    | some d =>
      simp only [Option.map_some, Option.bind_some]
      rw [ih, ssc_ssc]

theorem StateSwap : Targets.StateSwap := by
  intro n h M i j t hi hj
  have hstart : ssc i j (bbStart n h) = bbStart n h := by
    have h1 : ¬ (⟨0, h⟩ : Fin n) = i := fun e => hi e.symm
    have h2 : ¬ (⟨0, h⟩ : Fin n) = j := fun e => hj e.symm
    simp [ssc, ssw, bbStart, h1, h2]
  unfold HaltsAt
  constructor
  · rintro ⟨c', hrun, hstop⟩
    rw [run_swap, hstart] at hrun
    cases hr : run M t (bbStart n h) with
    | none => simp [hr] at hrun
    | some d =>
      simp only [hr, Option.map_some, Option.some.injEq] at hrun
      subst hrun
      rw [step_swap, ssc_ssc] at hstop
      exact ⟨d, rfl, by simpa using hstop⟩
  · rintro ⟨d, hr, hstop⟩
    refine ⟨ssc i j d, ?_, ?_⟩
    · rw [run_swap, hstart, hr]
      rfl
    · rw [step_swap, ssc_ssc, hstop]
      rfl

end DLBAParity.Solved
