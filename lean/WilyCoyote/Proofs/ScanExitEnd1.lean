import WilyCoyote.Targets
/-!
# WC-126 `ScanExitEnd1`

Exit at the end of a zero-free word `w` that ends in danger-automaton state `1`:
starting from `scanCfg w []` at cell `w.length + 1`, 12 local steps at the right end
write `[s2, s1, s1, s2, s2]` and position state `A` on the remaining `w.length - 1`
nonzero cells of `(scanMids 0 u').reverse`, which then sweep left to cell `0` in
`w.length - 1` more steps (`w.length + 11` steps total), leaving `visitWord w`.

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

private theorem flipSym_ne_s0 {x : Sym} (hx : x ≠ s0) : flipSym x ≠ s0 := by
  cases x <;> simp_all [flipSym]

private theorem scanMid_ne_s0 (a : Nat) {x : Sym} (hx : x ≠ s0) : scanMid a x ≠ s0 := by
  cases a with
  | zero => exact hx
  | succ n =>
    cases n with
    | zero => exact flipSym_ne_s0 hx
    | succ _ => exact hx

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
  | cons y t ih => intro a ha; exact ih (dangerStep a y) (dangerStep_dead a y ha)

private theorem le_two_of_foldl_eq_one (w : List Sym) (a : Nat)
    (h : w.foldl dangerStep a = 1) : a ≤ 2 := by
  rcases a with _ | _ | _ | a
  · omega
  · omega
  · omega
  · have hd := foldl_dangerStep_dead w (a + 1 + 1 + 1) (by omega)
    rw [h] at hd; omega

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

private theorem scanMids_length (u : List Sym) :
    ∀ a, (scanMids a u).length = u.length := by
  induction u with
  | nil => intro _; rfl
  | cons y t ih => intro a; simp [scanMids, ih]

private theorem scanMids_ne_s0 (u : List Sym) :
    ∀ a, (∀ z ∈ u, z ≠ s0) → ∀ z ∈ scanMids a u, z ≠ s0 := by
  induction u with
  | nil => intro _ _ _ hz; cases hz
  | cons y t ih =>
    intro a hne z hz
    simp only [scanMids, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact scanMid_ne_s0 a (hne y (by simp))
    · exact ih (dangerStep a y) (fun w hw => hne w (by simp [hw])) z hz

private theorem scanOut_state1 (u : List Sym) (h1 : dangerRun u = 1) :
    ∃ u' x, u = u' ++ [x] ∧
      scanOut u = scanMids 0 u' ++ [s0] := by
  revert h1
  refine reverse_ind (P := fun u => dangerRun u = 1 →
      ∃ u' x, u = u' ++ [x] ∧ scanOut u = scanMids 0 u' ++ [s0]) ?_ ?_ u
  · intro h; simp [dangerRun] at h
  · intro u' x _ h1
    refine ⟨u', x, rfl, ?_⟩
    rw [scanOut_snoc]
    simp only [dangerRun, List.foldl_append, List.foldl_cons, List.foldl_nil] at h1
    have hlast : scanLast (dangerRun u') x = s0 := by
      unfold dangerRun
      rcases ha : List.foldl dangerStep 0 u' with _ | _ | _ | a <;> cases x <;>
        simp_all [dangerStep, scanLast]
    rw [hlast]

private theorem visitAux_end1 (u' : List Sym) (x : Sym) :
    ∀ a, (u' ++ [x]).foldl dangerStep a = 1 →
      (scanMids a u').map flipSym ++ [s2, s1, s1, s2, s2] = visitAux a (u' ++ [x]) := by
  induction u' with
  | nil =>
    intro a h1
    simp only [List.nil_append, List.foldl_cons, List.foldl_nil] at h1
    simp [scanMids, visitAux, h1]
  | cons y t ih =>
    intro a h1
    simp only [List.cons_append, List.foldl_cons] at h1
    have hle : dangerStep a y ≤ 2 := le_two_of_foldl_eq_one (t ++ [x]) (dangerStep a y) h1
    simp only [scanMids, List.map_cons, List.cons_append]
    rw [ih (dangerStep a y) h1]
    have hne : t ++ [x] ≠ [] := by simp
    cases ht : t ++ [x] with
    | nil => exact absurd ht hne
    | cons z t' =>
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

private theorem end1_prefix_pos (L : List Sym) (p : Int) (hp : 1 ≤ p) :
    ∀ j < 12, ∀ d e, runP j (⟨A, s0 :: L, s0, []⟩, p + 1) = some (d, e) → 1 ≤ e := by
  intro j hj d e hrun
  have hcases :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
      j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [runP, stepP, coyote, Option.map_some, move, Option.bind_some,
      Option.some.injEq, Prod.mk.injEq] at hrun; omega)

theorem ScanExitEnd1 : Targets.ScanExitEnd1 := by
  intro w hne h1
  obtain ⟨u', x, rfl, hout1⟩ := scanOut_state1 w h1
  have hrev : (scanOut (u' ++ [x])).reverse = s0 :: (scanMids 0 u').reverse := by
    rw [hout1, List.reverse_append]; rfl
  have hlen : (scanMids 0 u').reverse.length = u'.length := by
    rw [List.length_reverse, scanMids_length]
  have hzf : ∀ z ∈ (scanMids 0 u').reverse, z ≠ s0 := by
    intro z hz
    rw [List.mem_reverse] at hz
    exact scanMids_ne_s0 u' 0 (fun a ha => hne a (by simp [ha])) z hz
  have hpeq : ((u' ++ [x]).length : Int) + 1 = ((scanMids 0 u').reverse.length : Int) + 2 := by
    rw [hlen, List.length_append, List.length_singleton]; omega
  have hcfg : scanCfg (u' ++ [x]) [] = ⟨A, s0 :: (scanMids 0 u').reverse, s0, []⟩ := by
    simp [scanCfg, h1, scanState, hrev]
  cases hL : (scanMids 0 u').reverse with
  | nil =>
    have h12 : runP 12 (⟨A, [s0], s0, []⟩, 2) =
        some (⟨A, [], s0, [s2, s1, s1, s2, s2]⟩, 0) := by
      simp [runP, stepP, coyote, move]
    have hu'nil : u' = [] := by
      have : u'.length = 0 := by simpa [hL] using hlen.symm
      exact List.eq_nil_of_length_eq_zero this
    subst hu'nil
    refine ⟨12, ?_, ?_⟩
    · rw [hcfg, hL]
      simpa [visitWord, visitAux, show dangerStep 0 x = 1 from h1] using h12
    · intro j hj d e hrun
      rw [hcfg, hL] at hrun
      exact end1_prefix_pos [] 1 (by omega) j hj d e hrun
  | cons h l' =>
    rw [hL] at hzf
    have hh : h ≠ s0 := hzf h (by simp)
    have hl' : ∀ z ∈ l', z ≠ s0 := fun z hz => hzf z (by simp [hz])
    have h12 : runP 12 (⟨A, s0 :: h :: l', s0, []⟩, ((h :: l').length : Int) + 2) =
        some (⟨A, l', h, [s2, s1, s1, s2, s2]⟩, (l'.length : Int) + 1) := by
      simp [runP, stepP, coyote, move]
      omega
    obtain ⟨hSweep, hPos⟩ := aSweepLeft l' h [s2, s1, s1, s2, s2] hh hl'
    refine ⟨12 + (l'.length + 1), ?_, ?_⟩
    · rw [hpeq, hcfg, hL, runP_add, h12, Option.bind_some, hSweep]
      congr 3
      have hback : (h :: l').reverse = scanMids 0 u' := by
        rw [← hL, List.reverse_reverse]
      rw [hback]
      exact visitAux_end1 u' x 0 h1
    · intro j hj d e hrun
      rw [hpeq, hcfg, hL] at hrun
      by_cases hlt12 : j < 12
      · exact end1_prefix_pos (h :: l') ((h :: l').length + 1) (by omega) j hlt12 d e (by simpa [Int.add_assoc] using hrun)
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ j by omega)
        rw [runP_add, h12, Option.bind_some] at hrun
        exact hPos j' (by omega) d e hrun

end WilyCoyote.Solved
