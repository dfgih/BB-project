import WilyCoyote.Targets
/-!
# WC-119 `ScanStep0`

One cell of the B-visit scan in danger-automaton state `0` (machine state `B` on the
new cell `y ≠ s0`): one step of `B` on `s1` (`0RA`) or `s2` (`2RC`) advances from
`scanCfg u (y :: rest)` to `scanCfg (u ++ [y]) rest` while staying on cells `≥ 1`.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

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

private theorem dangerRun_snoc (u : List Sym) (y : Sym) :
    dangerRun (u ++ [y]) = dangerStep (dangerRun u) y := by
  simp [dangerRun]

private theorem getLast?_snoc (u : List Sym) (y : Sym) : (u ++ [y]).getLast? = some y := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' => simpa [List.getLast?_cons_cons] using ih

private theorem scanMids_append (u : List Sym) :
    ∀ a v, scanMids a (u ++ v) = scanMids a u ++ scanMids (u.foldl dangerStep a) v := by
  induction u with
  | nil => intro _ _; rfl
  | cons x t ih => intro a v; simp [scanMids, ih]

private theorem scanOut_snoc (u : List Sym) (y : Sym) :
    scanOut (u ++ [y]) = scanMids 0 u ++ [scanLast (dangerRun u) y] := by
  unfold scanOut
  rw [getLast?_snoc,
    List.dropLast_append_of_ne_nil (List.cons_ne_nil y []),
    List.dropLast_singleton, List.append_nil]

private theorem scanOut_eq_mids_of_zero (u : List Sym) (h0 : dangerRun u = 0) :
    scanOut u = scanMids 0 u := by
  revert h0
  refine reverse_ind (P := fun u => dangerRun u = 0 → scanOut u = scanMids 0 u) ?_ ?_ u
  · intro _; rfl
  · intro u' x _ h0
    rw [scanOut_snoc, scanMids_append]
    simp only [dangerRun, List.foldl_append, List.foldl_cons, List.foldl_nil] at h0
    have hlast : scanLast (dangerRun u') x = scanMid (dangerRun u') x := by
      unfold dangerRun
      rcases ha : List.foldl dangerStep 0 u' with _ | _ | _ | a <;> cases x <;>
        simp_all [dangerStep, scanLast, scanMid]
    unfold dangerRun at hlast ⊢
    simp [scanMids, hlast]

theorem ScanStep0 : Targets.ScanStep0 := by
  intro u y rest hne h0
  have hy : y ≠ s0 := hne y (by simp)
  have hrun' : dangerRun (u ++ [y]) = dangerStep 0 y := by rw [dangerRun_snoc, h0]
  have hout : scanOut (u ++ [y]) = scanOut u ++ [scanLast 0 y] := by
    rw [scanOut_snoc, scanOut_eq_mids_of_zero u h0, h0]
  cases y with
  | s0 => exact absurd rfl hy
  | s1 =>
    refine ⟨1, ?_, ?_⟩
    · simp only [scanCfg, h0, hrun', hout, dangerStep, scanState, scanLast,
        List.headD_cons, List.tail_cons, List.reverse_append, List.reverse_singleton,
        List.singleton_append, runP, stepP, coyote, Option.map_some, move, Option.bind_some]
      cases rest <;> simp [List.headD, List.tail] <;> omega
    · intro j hj d e hrun
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · simp only [runP, Option.some.injEq, Prod.mk.injEq] at hrun; omega
      · simp only [scanCfg, h0, scanState, List.headD_cons, List.tail_cons,
          runP, stepP, coyote, Option.map_some, move, Option.bind_some,
          Option.some.injEq, Prod.mk.injEq] at hrun
        omega
  | s2 =>
    refine ⟨1, ?_, ?_⟩
    · simp only [scanCfg, h0, hrun', hout, dangerStep, scanState, scanLast, scanMid,
        List.headD_cons, List.tail_cons, List.reverse_append, List.reverse_singleton,
        List.singleton_append, runP, stepP, coyote, Option.map_some, move, Option.bind_some]
      cases rest <;> simp [List.headD, List.tail] <;> omega
    · intro j hj d e hrun
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · simp only [runP, Option.some.injEq, Prod.mk.injEq] at hrun; omega
      · simp only [scanCfg, h0, scanState, List.headD_cons, List.tail_cons,
          runP, stepP, coyote, Option.map_some, move, Option.bind_some,
          Option.some.injEq, Prod.mk.injEq] at hrun
        omega

end WilyCoyote.Solved
