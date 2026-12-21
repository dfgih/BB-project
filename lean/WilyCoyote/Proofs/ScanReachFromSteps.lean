import WilyCoyote.Targets
/-!
# WC-123 `ScanReachFromSteps`

The three one-cell scan step lemmas (`ScanStep0`, `ScanStep1`, `ScanStep2`) yield
`ScanReach` by reverse induction on the scanned prefix `u`.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

private theorem runP_add (m n : Nat) (x : Config × Int) :
    runP (m + n) x = (runP m x).bind (runP n) := by
  induction m generalizing x with
  | zero => simp [runP]
  | succ m ih =>
    rw [Nat.add_right_comm, runP, runP]
    cases h : stepP x with
    | none => simp
    | some x' => simp [ih]

private theorem staysRight_add {k1 k2 : Nat} {c c' : Config} {p p' : Int}
    (h1 : runP k1 (c, p) = some (c', p'))
    (hs1 : StaysRight k1 c p) (hs2 : StaysRight k2 c' p') :
    StaysRight (k1 + k2) c p := by
  intro j hj d e hrun
  by_cases hle : j ≤ k1
  · exact hs1 j hle d e hrun
  · have hge : k1 ≤ j := by omega
    obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [runP_add, h1, Option.bind_some] at hrun
    exact hs2 j' (by omega) d e hrun

private theorem dangerStep_dead (a : Nat) (x : Sym) (ha : 3 ≤ a) : 3 ≤ dangerStep a x := by
  rcases a with _ | _ | _ | a
  · omega
  · omega
  · omega
  · simp [dangerStep]

private theorem reverse_ind {P : List Sym → Prop}
    (hnil : P []) (hsnoc : ∀ u y, P u → P (u ++ [y])) (u : List Sym) : P u := by
  suffices ∀ (r : List Sym), P r.reverse by
    simpa using this u.reverse
  intro r
  induction r with
  | nil => exact hnil
  | cons y r' ih =>
    rw [List.reverse_cons]
    exact hsnoc r'.reverse y ih

private theorem dangerRun_dropLast_le_two (u : List Sym) (h : dangerRun u ≤ 2) :
    dangerRun u.dropLast ≤ 2 := by
  revert h; refine reverse_ind (P := fun u => dangerRun u ≤ 2 → dangerRun u.dropLast ≤ 2) ?_ ?_ u
  · intro _; simp [dangerRun]
  · intro u' y _ h'
    simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil y []),
      List.dropLast_singleton, List.append_nil]
    simp only [dangerRun, List.foldl_append, List.foldl_cons, List.foldl_nil] at h'
    unfold dangerRun
    rcases hst : List.foldl dangerStep 0 u' with _ | _ | _ | n
    · omega
    · omega
    · omega
    · have hd := dangerStep_dead (n + 1 + 1 + 1) y (by omega)
      rw [hst] at h'
      omega

theorem ScanReachFromSteps : Targets.ScanReachFromSteps := by
  intro h0 h1 h2 u
  refine reverse_ind (P := fun u => ∀ rest, (∀ z ∈ u, z ≠ s0) → dangerRun u.dropLast ≤ 2 → ∃ k, runP k (⟨B, [], (u ++ rest).headD s0, (u ++ rest).tail⟩, 1) = some (scanCfg u rest, (u.length : Int) + 1) ∧ StaysRight k ⟨B, [], (u ++ rest).headD s0, (u ++ rest).tail⟩ 1) ?_ ?_ u
  · intro rest _ _
    refine ⟨0, ?_, ?_⟩
    · simp [runP, scanCfg, dangerRun, scanState, scanOut]
    · intro j hj d e hrun
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [runP, Option.some.injEq, Prod.mk.injEq] at hrun
      omega
  · intro u' y ih rest hne hdl
    have hdl' : dangerRun u' ≤ 2 := by
      simpa [List.dropLast_append_of_ne_nil (List.cons_ne_nil y [])] using hdl
    have hdl'' : dangerRun u'.dropLast ≤ 2 := dangerRun_dropLast_le_two u' hdl'
    have hne' : ∀ z ∈ u', z ≠ s0 := fun z hz => hne z (by simp [hz])
    obtain ⟨k1, hrun1, hs1⟩ := ih (y :: rest) hne' hdl''
    have hstep :
        ∃ k2, runP k2 (scanCfg u' (y :: rest), (u'.length : Int) + 1) =
            some (scanCfg (u' ++ [y]) rest, (u'.length : Int) + 2) ∧
          StaysRight k2 (scanCfg u' (y :: rest)) ((u'.length : Int) + 1) := by
      rcases hd : dangerRun u' with _ | _ | _ | n
      · exact h0 u' y rest hne hd
      · exact h1 u' y rest hne hd
      · exact h2 u' y rest hne hd
      · omega
    obtain ⟨k2, hrun2, hs2⟩ := hstep
    refine ⟨k1 + k2, ?_, ?_⟩
    · have hassoc : (u' ++ [y]) ++ rest = u' ++ (y :: rest) := by simp
      rw [hassoc, runP_add, hrun1, Option.bind_some, hrun2]
      congr 2
      simp only [List.length_append, List.length_singleton]
      omega
    · have hassoc : (u' ++ [y]) ++ rest = u' ++ (y :: rest) := by simp
      rw [hassoc]
      exact staysRight_add hrun1 hs1 hs2

end WilyCoyote.Solved
