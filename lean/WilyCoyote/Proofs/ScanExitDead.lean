import WilyCoyote.Targets
/-!
# WC-124 `ScanExitDead`

Exit after the danger automaton dies: from `scanCfg u rest` where `dangerRun u.dropLast ≤ 2`
and `2 < dangerRun u` on a zero-free word `u ++ rest`, the head sweeps back to cell `0`
in state `A` reading `s0`, leaving `visitWord (u ++ rest)` to its right.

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

private theorem le_two_of_foldl_eq_two (w : List Sym) (a : Nat)
    (h : w.foldl dangerStep a = 2) : a ≤ 2 := by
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

private theorem visitAux_dead_nil (u' : List Sym) :
    ∀ a, u'.foldl dangerStep a = 2 →
      (scanMids a u').map flipSym ++ [s1, s2, s2] = visitAux a (u' ++ [s2]) := by
  induction u' with
  | nil =>
    intro a ha
    subst ha
    rfl
  | cons y t ih =>
    intro a h2
    simp only [List.foldl_cons] at h2
    have hle : dangerStep a y ≤ 2 := le_two_of_foldl_eq_two t (dangerStep a y) h2
    simp only [scanMids, List.map_cons, List.cons_append]
    rw [ih (dangerStep a y) h2]
    have hne : t ++ [s2] ≠ [] := by simp
    cases ht : t ++ [s2] with
    | nil => exact absurd ht hne
    | cons x t' =>
      unfold visitAux
      match hd : dangerStep a y with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | n + 3 => omega

private theorem visitAux_dead_cons (u' : List Sym) (x : Sym) (rest : List Sym) :
    ∀ a, u'.foldl dangerStep a = 2 →
      (scanMids a u').map flipSym ++ s1 :: flipSym x :: rest =
        visitAux a ((u' ++ [s2]) ++ x :: rest) := by
  induction u' with
  | nil =>
    intro a ha
    subst ha
    rfl
  | cons y t ih =>
    intro a h2
    simp only [List.foldl_cons] at h2
    have hle : dangerStep a y ≤ 2 := le_two_of_foldl_eq_two t (dangerStep a y) h2
    simp only [scanMids, List.map_cons, List.cons_append]
    rw [ih (dangerStep a y) h2]
    have hne : (t ++ [s2]) ++ x :: rest ≠ [] := by simp
    cases ht : (t ++ [s2]) ++ x :: rest with
    | nil => exact absurd ht hne
    | cons x' t' =>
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

theorem ScanExitDead : Targets.ScanExitDead := by
  intro u rest hne hdl hdu
  have hneu : ∀ z ∈ u, z ≠ s0 := fun z hz => hne z (by simp [hz])
  have hdeadForm : ∃ u', u = u' ++ [s2] ∧ dangerRun u' = 2 := by
    refine reverse_ind (P := fun u => (∀ z ∈ u, z ≠ s0) → dangerRun u.dropLast ≤ 2 →
        2 < dangerRun u → ∃ u', u = u' ++ [s2] ∧ dangerRun u' = 2) ?_ ?_ u hneu hdl hdu
    · intro _ _ h; simp [dangerRun] at h
    · intro u' y _ hneu' hdl' hdu'
      have hy : y ≠ s0 := hneu' y (by simp)
      have hdl'' : dangerRun u' ≤ 2 := by
        simpa [List.dropLast_append_of_ne_nil (List.cons_ne_nil y [])] using hdl'
      simp only [dangerRun, List.foldl_append, List.foldl_cons, List.foldl_nil] at hdu'
      unfold dangerRun at hdl'' ⊢
      rcases ha : List.foldl dangerStep 0 u' with _ | _ | _ | a <;> cases y <;>
        simp_all [dangerStep]
  obtain ⟨u', rfl, hu'2⟩ := hdeadForm
  have hu3 : dangerRun (u' ++ [s2]) = 3 := by rw [dangerRun_snoc, hu'2]; rfl
  have hout : scanOut (u' ++ [s2]) = scanMids 0 u' ++ [s2] := by
    rw [scanOut_snoc, hu'2]; rfl
  have hrev : (scanOut (u' ++ [s2])).reverse = s2 :: (scanMids 0 u').reverse := by
    rw [hout, List.reverse_append]; rfl
  have hlen : (scanMids 0 u').reverse.length = u'.length := by
    rw [List.length_reverse, scanMids_length]
  have hzf : ∀ z ∈ (scanMids 0 u').reverse, z ≠ s0 := by
    intro z hz
    rw [List.mem_reverse] at hz
    exact scanMids_ne_s0 u' 0 (fun a ha => hneu a (by simp [ha])) z hz
  have hpeq : ((u' ++ [s2]).length : Int) + 1 = ((scanMids 0 u').reverse.length : Int) + 2 := by
    rw [hlen, List.length_append, List.length_singleton]; omega
  cases rest with
  | nil =>
    have h3 : runP 3 (scanCfg (u' ++ [s2]) [], ((scanMids 0 u').reverse.length : Int) + 2) =
        some (⟨A, (scanMids 0 u').reverse, s2, [s2, s2]⟩,
              ((scanMids 0 u').reverse.length : Int) + 1) := by
      simp [scanCfg, hu3, scanState, hrev, runP, stepP, coyote, move]
      omega
    obtain ⟨hSweep, hPos⟩ := aSweepLeft (scanMids 0 u').reverse s2 [s2, s2] (by decide) hzf
    refine ⟨3 + ((scanMids 0 u').reverse.length + 1), ?_, ?_⟩
    · rw [hpeq, runP_add, h3, Option.bind_some, hSweep]
      congr 3
      simp only [List.append_nil, List.reverse_cons, List.reverse_reverse,
        List.map_append, List.map_singleton, flipSym, List.append_assoc, List.singleton_append]
      exact visitAux_dead_nil u' 0 hu'2
    · intro j hj d e hrun
      rw [hpeq] at hrun
      by_cases hlt3 : j < 3
      · have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases this with rfl | rfl | rfl <;>
          (simp only [scanCfg, hu3, scanState, hrev, List.headD_nil, List.tail_nil,
            runP, stepP, coyote, Option.map_some, move, Option.bind_some,
            Option.some.injEq, Prod.mk.injEq] at hrun; omega)
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ j by omega)
        rw [runP_add, h3, Option.bind_some] at hrun
        exact hPos j' (by omega) d e hrun
  | cons x t =>
    have hx : x ≠ s0 := hne x (by simp)
    have h1 : runP 1 (scanCfg (u' ++ [s2]) (x :: t), ((scanMids 0 u').reverse.length : Int) + 2) =
        some (⟨A, (scanMids 0 u').reverse, s2, flipSym x :: t⟩,
              ((scanMids 0 u').reverse.length : Int) + 1) := by
      cases x with
      | s0 => exact absurd rfl hx
      | s1 => simp [scanCfg, hu3, scanState, hrev, flipSym, runP, stepP, coyote, move]; omega
      | s2 => simp [scanCfg, hu3, scanState, hrev, flipSym, runP, stepP, coyote, move]; omega
    obtain ⟨hSweep, hPos⟩ := aSweepLeft (scanMids 0 u').reverse s2 (flipSym x :: t) (by decide) hzf
    refine ⟨1 + ((scanMids 0 u').reverse.length + 1), ?_, ?_⟩
    · rw [hpeq, runP_add, h1, Option.bind_some, hSweep]
      congr 3
      simp only [List.reverse_cons, List.reverse_reverse, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append]
      simpa [visitWord, List.append_assoc, show flipSym s2 = s1 from rfl] using visitAux_dead_cons u' x t 0 hu'2
    · intro j hj d e hrun
      rw [hpeq] at hrun
      cases j with
      | zero =>
        simp only [runP, Option.some.injEq, Prod.mk.injEq] at hrun
        omega
      | succ j' =>
        rw [show j' + 1 = 1 + j' by omega, runP_add, h1, Option.bind_some] at hrun
        exact hPos j' (by omega) d e hrun

end WilyCoyote.Solved
