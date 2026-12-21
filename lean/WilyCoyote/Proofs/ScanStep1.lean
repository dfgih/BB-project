import WilyCoyote.Targets
/-!
# WC-120 `ScanStep1`

One cell of the B-visit scan in danger-automaton state `1` (machine state `A` on the
new cell `y ≠ s0`, with `s0` immediately behind the head): 3 steps rewrite that `s0`
to `s1` and advance to `scanCfg (u ++ [y]) rest` while staying on cells `≥ 1`.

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

private theorem scanOut_state1 (u : List Sym) (h1 : dangerRun u = 1) :
    ∃ u' x, u = u' ++ [x] ∧
      scanOut u = scanMids 0 u' ++ [s0] ∧
      scanMids 0 u = scanMids 0 u' ++ [s1] := by
  revert h1
  refine reverse_ind (P := fun u => dangerRun u = 1 →
      ∃ u' x, u = u' ++ [x] ∧ scanOut u = scanMids 0 u' ++ [s0] ∧
        scanMids 0 u = scanMids 0 u' ++ [s1]) ?_ ?_ u
  · intro h; simp [dangerRun] at h
  · intro u' x _ h1
    refine ⟨u', x, rfl, ?_, ?_⟩
    · rw [scanOut_snoc]
      simp only [dangerRun, List.foldl_append, List.foldl_cons, List.foldl_nil] at h1
      have hlast : scanLast (dangerRun u') x = s0 := by
        unfold dangerRun
        rcases ha : List.foldl dangerStep 0 u' with _ | _ | _ | a <;> cases x <;>
          simp_all [dangerStep, scanLast]
      rw [hlast]
    · rw [scanMids_append]
      simp only [dangerRun, List.foldl_append, List.foldl_cons, List.foldl_nil] at h1
      have hmid : scanMid (dangerRun u') x = s1 := by
        unfold dangerRun
        rcases ha : List.foldl dangerStep 0 u' with _ | _ | _ | a <;> cases x <;>
          simp_all [dangerStep, scanMid, flipSym]
      unfold dangerRun at hmid
      simp [scanMids, hmid]

theorem ScanStep1 : Targets.ScanStep1 := by
  intro u y rest hne h1
  have hy : y ≠ s0 := hne y (by simp)
  obtain ⟨u', x, rfl, hout1, hmids1⟩ := scanOut_state1 u h1
  have hrun' : dangerRun ((u' ++ [x]) ++ [y]) = dangerStep 1 y := by rw [dangerRun_snoc, h1]
  have hout2 : scanOut ((u' ++ [x]) ++ [y]) = scanMids 0 u' ++ [s1, scanLast 1 y] := by
    rw [scanOut_snoc, hmids1, h1, List.append_assoc]; rfl
  have hrev1 : (scanOut (u' ++ [x])).reverse = s0 :: (scanMids 0 u').reverse := by
    rw [hout1, List.reverse_append]; rfl
  have hrev2 : (scanOut ((u' ++ [x]) ++ [y])).reverse =
      scanLast 1 y :: s1 :: (scanMids 0 u').reverse := by
    rw [hout2, List.reverse_append]; rfl
  cases y with
  | s0 => exact absurd rfl hy
  | s1 =>
    refine ⟨3, ?_, ?_⟩
    · simp only [scanCfg, h1, hrun', hrev1, hrev2, dangerStep, scanState, scanLast, scanMid,
        flipSym, List.headD_cons, List.tail_cons, runP, stepP, coyote, Option.map_some, move,
        Option.bind_some]
      cases rest <;> simp [List.headD, List.tail] <;> omega
    · intro j hj d e hrun
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;>
        (simp only [scanCfg, h1, hrev1, scanState, List.headD_cons, List.tail_cons,
          runP, stepP, coyote, Option.map_some, move, Option.bind_some,
          Option.some.injEq, Prod.mk.injEq, List.length_append, List.length_singleton] at hrun;
         omega)
  | s2 =>
    refine ⟨3, ?_, ?_⟩
    · simp only [scanCfg, h1, hrun', hrev1, hrev2, dangerStep, scanState, scanLast,
        List.headD_cons, List.tail_cons, runP, stepP, coyote, Option.map_some, move,
        Option.bind_some]
      cases rest <;> simp [List.headD, List.tail] <;> omega
    · intro j hj d e hrun
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;>
        (simp only [scanCfg, h1, hrev1, scanState, List.headD_cons, List.tail_cons,
          runP, stepP, coyote, Option.map_some, move, Option.bind_some,
          Option.some.injEq, Prod.mk.injEq, List.length_append, List.length_singleton] at hrun;
         omega)

end WilyCoyote.Solved
