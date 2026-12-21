import WilyCoyote.Targets
import WilyCoyote.Basic
/-!
# WC-125 `ScanExitEnd0`

Exit at the end of a zero-free word `w` that ends in danger-automaton state `0`.

In `scanCfg w []`, the head stands on the blank cell `(w.length : Int) + 1` in state
`B` (`scanState 0 = B`) with `(scanOut w).reverse` to its left. One step of `B` on `0`
writes `2`, moves left, and enters state `A`. Because `dangerRun w = 0`, every symbol
in `scanOut w` is nonzero (`scanLast a y = s0` only occurs when `dangerStep a y = 1`),
so state `A` sweeps left across all `w.length` cells in `w.length` steps, flipping
each symbol and landing on cell `0` in state `A` reading `0` after `w.length + 1`
steps total, leaving `(scanOut w).map flipSym ++ [s2] = visitWord w` to its right.

Machine facts originate from the Busy Beaver Challenge community
(https://wiki.bbchallenge.org/wiki/Wily_Coyote).
-/

namespace WilyCoyote.Solved
open Sym St

private theorem flipSym_ne_s0 {x : Sym} (hx : x ≠ s0) : flipSym x ≠ s0 := by
  cases x <;> simp_all [flipSym]

private theorem scanMid_ne_s0 (a : Nat) {x : Sym} (hx : x ≠ s0) : scanMid a x ≠ s0 := by
  cases a with
  | zero => exact hx
  | succ n =>
    cases n with
    | zero => exact flipSym_ne_s0 hx
    | succ _ => exact hx

private theorem scanLast_ne_s0_of_dangerStep_zero (a : Nat) (y : Sym)
    (hy : y ≠ s0) (h0 : dangerStep a y = 0) : scanLast a y ≠ s0 := by
  rcases a with _ | _ | _ | a <;> cases y <;> simp_all [dangerStep, scanLast, scanMid]

private theorem dangerStep_dead (a : Nat) (x : Sym) (ha : 3 ≤ a) : 3 ≤ dangerStep a x := by
  rcases a with _ | _ | _ | a
  · omega
  · omega
  · omega
  · simp [dangerStep]

private theorem foldl_dangerStep_dead (w : List Sym) :
    ∀ a, 3 ≤ a → 3 ≤ w.foldl dangerStep a := by
  induction w with
  | nil => intro a ha; exact ha
  | cons y t ih =>
    intro a ha
    exact ih (dangerStep a y) (dangerStep_dead a y ha)

private theorem le_two_of_foldl_dangerStep_zero (w : List Sym) (a : Nat)
    (h : w.foldl dangerStep a = 0) : a ≤ 2 := by
  rcases a with _ | _ | _ | a
  · omega
  · omega
  · omega
  · have hd := foldl_dangerStep_dead w (a + 1 + 1 + 1) (by omega)
    rw [h] at hd
    omega

private def scanOutAux (a : Nat) (u : List Sym) : List Sym :=
  match u.getLast? with
  | none => []
  | some y => scanMids a u.dropLast ++ [scanLast (u.dropLast.foldl dangerStep a) y]

private theorem scanOutAux_cons_cons (a : Nat) (y x : Sym) (t : List Sym) :
    scanOutAux a (y :: x :: t) = scanMid a y :: scanOutAux (dangerStep a y) (x :: t) := by
  unfold scanOutAux
  have hlast : (y :: x :: t).getLast? = (x :: t).getLast? := by
    simp [List.getLast?_cons_cons]
  rw [hlast]
  cases h : (x :: t).getLast? with
  | none => simp at h
  | some z =>
    simp [List.dropLast_cons_of_ne_nil, scanMids]

private theorem scanOutAux_length (u : List Sym) :
    ∀ a, (scanOutAux a u).length = u.length := by
  induction u with
  | nil => intro _; rfl
  | cons y t ih =>
    cases t with
    | nil => intro _; rfl
    | cons x t' =>
      intro a
      rw [scanOutAux_cons_cons, List.length_cons, ih (dangerStep a y)]
      rfl

private theorem scanOutAux_ne_s0 (u : List Sym) :
    ∀ a, (∀ z ∈ u, z ≠ s0) → u.foldl dangerStep a = 0 → ∀ z ∈ scanOutAux a u, z ≠ s0 := by
  induction u with
  | nil => intro _ _ _ _ hz; cases hz
  | cons y t ih =>
    cases t with
    | nil =>
      intro a hne h0 z hz
      simp only [scanOutAux, List.getLast?_singleton, List.dropLast_singleton,
        List.foldl_nil, scanMids, List.nil_append, List.mem_singleton] at hz
      subst hz
      exact scanLast_ne_s0_of_dangerStep_zero a y (hne y (by simp)) h0
    | cons x t' =>
      intro a hne h0 z hz
      rw [scanOutAux_cons_cons] at hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact scanMid_ne_s0 a (hne y (by simp))
      · exact ih (dangerStep a y) (fun w hw => hne w (by simp [hw])) h0 z hz

private theorem scanOutAux_map_flip_eq_visitAux (u : List Sym) :
    ∀ a, u.foldl dangerStep a = 0 →
      (scanOutAux a u).map flipSym ++ [s2] = visitAux a u := by
  induction u with
  | nil =>
    intro a _
    rfl
  | cons y t ih =>
    cases t with
    | nil =>
      intro a h0
      simp only [List.foldl_cons, List.foldl_nil] at h0
      simp only [scanOutAux, List.getLast?_singleton, List.dropLast_singleton,
        List.foldl_nil, scanMids, List.nil_append, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append, visitAux, h0]
    | cons x t' =>
      intro a h0
      simp only [List.foldl_cons] at h0
      have hle : dangerStep a y ≤ 2 := le_two_of_foldl_dangerStep_zero (x :: t') (dangerStep a y) h0
      rw [scanOutAux_cons_cons, List.map_cons, List.cons_append, ih (dangerStep a y) h0]
      unfold visitAux
      match hd : dangerStep a y with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | n + 3 => omega

private theorem aStep_ne_s0 (l r : List Sym) (x : Sym) (p : Int) (hx : x ≠ s0) :
    stepP (⟨A, l, x, r⟩, p) =
      some (match l with
            | [] => ⟨A, [], s0, flipSym x :: r⟩
            | y :: l' => ⟨A, l', y, flipSym x :: r⟩, p - 1) := by
  cases x with
  | s0 => exact absurd rfl hx
  | s1 => cases l <;> rfl
  | s2 => cases l <;> rfl

private theorem aSweepLeft (l : List Sym) :
    ∀ (x : Sym) (r : List Sym),
      x ≠ s0 → (∀ z ∈ l, z ≠ s0) →
      runP (l.length + 1) (⟨A, l, x, r⟩, (l.length : Int) + 1) =
        some (⟨A, [], s0, (x :: l).reverse.map flipSym ++ r⟩, 0) ∧
      ∀ j < l.length + 1, ∀ d e,
        runP j (⟨A, l, x, r⟩, (l.length : Int) + 1) = some (d, e) → 1 ≤ e := by
  induction l with
  | nil =>
    intro x r hx _
    constructor
    · simp only [List.length_nil, Int.natCast_zero, Int.zero_add,
        runP, aStep_ne_s0 [] r x 1 hx, Option.bind_some, List.reverse_singleton,
        List.map_singleton, List.singleton_append]
      rfl
    · intro j hj d e hrun
      simp only [List.length_nil] at hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [runP, Option.some.injEq, Prod.mk.injEq] at hrun
      omega
  | cons y l' ih =>
    intro x r hx hne
    have hy : y ≠ s0 := hne y (by simp)
    have hl' : ∀ z ∈ l', z ≠ s0 := fun z hz => hne z (by simp [hz])
    have hstep : stepP (⟨A, y :: l', x, r⟩, ((y :: l').length : Int) + 1) =
        some (⟨A, l', y, flipSym x :: r⟩, (l'.length : Int) + 1) := by
      rw [aStep_ne_s0 (y :: l') r x _ hx]
      congr 2
      simp only [List.length_cons]
      omega
    obtain ⟨ihRun, ihPos⟩ := ih y (flipSym x :: r) hy hl'
    constructor
    · show runP (l'.length + 1 + 1) (⟨A, y :: l', x, r⟩, ((y :: l').length : Int) + 1) = _
      rw [runP, hstep, Option.bind_some, ihRun]
      congr 2
      simp [List.reverse_cons, List.map_append, List.append_assoc]
    · intro j hj d e hrun
      cases j with
      | zero =>
        simp only [runP, Option.some.injEq, Prod.mk.injEq] at hrun
        omega
      | succ j' =>
        rw [runP, hstep, Option.bind_some] at hrun
        exact ihPos j' (by simp only [List.length_cons] at hj; omega) d e hrun

theorem ScanExitEnd0 : Targets.ScanExitEnd0 := by
  intro w hne h0
  cases w with
  | nil =>
    refine ⟨1, ?_, ?_⟩
    · rfl
    · intro j hj d e hrun
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [runP, Option.some.injEq, Prod.mk.injEq] at hrun
      omega
  | cons y t =>
    have hlen : (scanOut (y :: t)).length = (y :: t).length := scanOutAux_length (y :: t) 0
    have hneOut : ∀ z ∈ scanOut (y :: t), z ≠ s0 := scanOutAux_ne_s0 (y :: t) 0 hne h0
    cases hrev : (scanOut (y :: t)).reverse with
    | nil =>
      have hlen0 : (scanOut (y :: t)).length = 0 := by
        simpa [hrev] using (List.length_reverse (as := scanOut (y :: t))).symm
      simp [hlen] at hlen0
    | cons h l =>
      have hlLen : l.length + 1 = (y :: t).length := by
        have := List.length_reverse (as := scanOut (y :: t))
        rw [hrev, hlen] at this
        simpa using this
      have hneRev : ∀ z ∈ h :: l, z ≠ s0 := by
        intro z hz
        rw [← hrev, List.mem_reverse] at hz
        exact hneOut z hz
      have hh : h ≠ s0 := hneRev h (by simp)
      have hl : ∀ z ∈ l, z ≠ s0 := fun z hz => hneRev z (by simp [hz])
      have hstep0 : stepP (scanCfg (y :: t) [], ((y :: t).length : Int) + 1) =
          some (⟨A, l, h, [s2]⟩, (l.length : Int) + 1) := by
        simp only [scanCfg, h0, scanState, hrev, List.headD_nil, List.tail_nil,
          stepP, coyote, Option.map_some, move]
        congr 2
        omega
      obtain ⟨hSweep, hPos⟩ := aSweepLeft l h [s2] hh hl
      refine ⟨(y :: t).length + 1, ?_, ?_⟩
      · have hk : (y :: t).length + 1 = (l.length + 1) + 1 := by omega
        rw [hk, runP, hstep0, Option.bind_some, hSweep]
        have hback : (h :: l).reverse = scanOut (y :: t) := by
          rw [← hrev, List.reverse_reverse]
        rw [hback]
        have hvis : (scanOut (y :: t)).map flipSym ++ [s2] = visitWord (y :: t) :=
          scanOutAux_map_flip_eq_visitAux (y :: t) 0 h0
        rw [hvis]
      · intro j hj d e hrun
        cases j with
        | zero =>
          simp only [runP, Option.some.injEq, Prod.mk.injEq] at hrun
          omega
        | succ j' =>
          rw [runP, hstep0, Option.bind_some] at hrun
          exact hPos j' (by omega) d e hrun

end WilyCoyote.Solved
