import WilyCoyote.Targets
/-!
# WC-128 `VisitWordFromScan`

`ScanReach` plus the three exit lemmas (`ScanExitDead`, `ScanExitEnd0`, `ScanExitEnd1`)
yield `VisitWordCorrect`.

Given a zero-free non-dangerous word `w`:
- If `dangerRun w ≤ 2`, then `dangerRun w ∈ {0, 1}`; `ScanReach` reaches the end of `w`
  and `ScanExitEnd0` or `ScanExitEnd1` sweeps back to cell `0` leaving `visitWord w`.
- If `2 < dangerRun w`, split `w = u ++ rest` at the shortest prefix `u` where
  `2 < dangerRun u` (so `dangerRun u.dropLast ≤ 2`); `ScanReach` reaches `scanCfg u rest`
  and `ScanExitDead` sweeps back to cell `0` leaving `visitWord (u ++ rest)`.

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

private theorem first_dead_prefix (w : List Sym) (hd : 2 < dangerRun w) :
    ∃ u rest, w = u ++ rest ∧ dangerRun u.dropLast ≤ 2 ∧ 2 < dangerRun u := by
  revert hd; refine reverse_ind (P := fun w => 2 < dangerRun w → ∃ u rest, w = u ++ rest ∧ dangerRun u.dropLast ≤ 2 ∧ 2 < dangerRun u) ?_ ?_ w
  · intro h; simp [dangerRun] at h
  · intro w' y ih h
    by_cases hle : dangerRun w' ≤ 2
    · refine ⟨w' ++ [y], [], by simp, ?_, h⟩
      simpa [List.dropLast_append_of_ne_nil (List.cons_ne_nil y [])] using hle
    · obtain ⟨u, rest, hw', hdl, hdu⟩ := ih (by omega)
      refine ⟨u, rest ++ [y], ?_, hdl, hdu⟩
      simp [hw']

private theorem combine_scan_exit {w v : List Sym} {c : Config} {p : Int} {k1 k2 : Nat}
    (h1 : runP k1 (⟨B, [], w.headD s0, w.tail⟩, 1) = some (c, p))
    (hs1 : StaysRight k1 ⟨B, [], w.headD s0, w.tail⟩ 1)
    (h2 : runP k2 (c, p) = some (⟨A, [], s0, v⟩, 0))
    (hs2 : ∀ j < k2, ∀ d e, runP j (c, p) = some (d, e) → 1 ≤ e) :
    BVisit w v := by
  refine ⟨k1 + k2, ⟨A, [], s0, v⟩, ?_, ?_, rfl⟩
  · rw [runP_add, h1, Option.bind_some, h2]
  · intro j hj d e hrun
    by_cases hle : j ≤ k1
    · exact hs1 j hle d e hrun
    · have hge : k1 ≤ j := by omega
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [runP_add, h1, Option.bind_some] at hrun
      exact hs2 j' (by omega) d e hrun

theorem VisitWordFromScan : Targets.VisitWordFromScan := by
  intro hReach hDead hEnd0 hEnd1 w hne hnd
  by_cases hle : dangerRun w ≤ 2
  · have hdl : dangerRun w.dropLast ≤ 2 := dangerRun_dropLast_le_two w hle
    obtain ⟨k1, hrun1, hs1⟩ := hReach w [] hne hdl
    rw [List.append_nil] at hrun1 hs1
    rcases hd : dangerRun w with _ | _ | _ | n
    · obtain ⟨k2, hrun2, hs2⟩ := hEnd0 w hne hd
      exact combine_scan_exit hrun1 hs1 hrun2 hs2
    · obtain ⟨k2, hrun2, hs2⟩ := hEnd1 w hne hd
      exact combine_scan_exit hrun1 hs1 hrun2 hs2
    · exact absurd hd hnd
    · omega
  · obtain ⟨u, rest, rfl, hdl, hdu⟩ := first_dead_prefix w (by omega)
    have hneu : ∀ z ∈ u, z ≠ s0 := fun z hz => hne z (by simp [hz])
    obtain ⟨k1, hrun1, hs1⟩ := hReach u rest hneu hdl
    obtain ⟨k2, hrun2, hs2⟩ := hDead u rest hne hdl hdu
    exact combine_scan_exit hrun1 hs1 hrun2 hs2

end WilyCoyote.Solved
