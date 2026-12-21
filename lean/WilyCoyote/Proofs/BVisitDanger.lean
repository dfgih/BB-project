import WilyCoyote.Targets
/-!
# WC-106 `BVisitDanger`

Run on its own, a B-visit to a zero-free word `x :: r` can only put state `B` on a `2`
at the right end (`c.right = []`) if `x :: r` is `Dangerous`.

Proof structure:
1. Local scan-step lemmas (`scanStep0`, `scanStep1`, `scanStep2`) show that while the
   danger automaton is alive, the isolated B-visit advances cell by cell through
   `scanCfg u rest` staying on cells `≥ 1`.
2. Three exit lemmas (`exitEnd0`, `exitEnd1`, `exitDead`) show that whenever a zero-free
   word `w` is not `Dangerous`, the B-visit reaches cell `0` after some finite number of
   steps `m` without halting.
3. If `runP k (⟨B, [], x, r⟩, 1) = some (c, p)` stayed on cells `≥ 1` up to step `k` and
   reached `c.state = B`, `c.head = s2`, `c.right = []`, then step `k + 1` moves right
   to cell `p + 1 ≥ 2` in state `C` reading `s0` and step `k + 2` halts (`none`).
   Hence no step can ever land on cell `0`, contradicting (2) unless `Dangerous (x :: r)`.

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

private theorem runP_none_mono {n m : Nat} (h : n ≤ m) (x : Config × Int)
    (hn : runP n x = none) : runP m x = none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [runP_add, hn]
  rfl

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
  revert h
  refine reverse_ind (P := fun u => dangerRun u ≤ 2 → dangerRun u.dropLast ≤ 2) ?_ ?_ u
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
  revert hd
  refine reverse_ind (P := fun w => 2 < dangerRun w →
      ∃ u rest, w = u ++ rest ∧ dangerRun u.dropLast ≤ 2 ∧ 2 < dangerRun u) ?_ ?_ w
  · intro h; simp [dangerRun] at h
  · intro w' y ih h
    by_cases hle : dangerRun w' ≤ 2
    · refine ⟨w' ++ [y], [], by simp, ?_, h⟩
      simpa [List.dropLast_append_of_ne_nil (List.cons_ne_nil y [])] using hle
    · obtain ⟨u, rest, hw', hdl, hdu⟩ := ih (by omega)
      refine ⟨u, rest ++ [y], ?_, hdl, hdu⟩
      simp [hw']

private theorem scanMids_append (u : List Sym) :
    ∀ a v, scanMids a (u ++ v) = scanMids a u ++ scanMids (u.foldl dangerStep a) v := by
  induction u with
  | nil => intro _ _; rfl
  | cons x t ih =>
    intro a v
    simp [scanMids, ih]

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

private theorem scanOut_state2 (u : List Sym) (h2 : dangerRun u = 2) :
    ∃ u' x, u = u' ++ [x] ∧
      scanOut u = scanMids 0 u' ++ [s2] ∧
      scanMids 0 u = scanMids 0 u' ++ [s2] := by
  revert h2
  refine reverse_ind (P := fun u => dangerRun u = 2 →
      ∃ u' x, u = u' ++ [x] ∧ scanOut u = scanMids 0 u' ++ [s2] ∧
        scanMids 0 u = scanMids 0 u' ++ [s2]) ?_ ?_ u
  · intro h; simp [dangerRun] at h
  · intro u' x _ h2
    refine ⟨u', x, rfl, ?_, ?_⟩
    · rw [scanOut_snoc]
      simp only [dangerRun, List.foldl_append, List.foldl_cons, List.foldl_nil] at h2
      have hlast : scanLast (dangerRun u') x = s2 := by
        unfold dangerRun
        rcases ha : List.foldl dangerStep 0 u' with _ | _ | _ | a <;> cases x <;>
          simp_all [dangerStep, scanLast, scanMid, flipSym]
      rw [hlast]
    · rw [scanMids_append]
      simp only [dangerRun, List.foldl_append, List.foldl_cons, List.foldl_nil] at h2
      have hmid : scanMid (dangerRun u') x = s2 := by
        unfold dangerRun
        rcases ha : List.foldl dangerStep 0 u' with _ | _ | _ | a <;> cases x <;>
          simp_all [dangerStep, scanMid, flipSym]
      unfold dangerRun at hmid
      simp [scanMids, hmid]

private theorem scanStep0 : Targets.ScanStep0 := by
  intro u y rest hne h0
  have hy : y ≠ s0 := hne y (by simp)
  have hrun' : dangerRun (u ++ [y]) = dangerStep 0 y := by
    rw [dangerRun_snoc, h0]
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

private theorem scanStep1 : Targets.ScanStep1 := by
  intro u y rest hne h1
  have hy : y ≠ s0 := hne y (by simp)
  obtain ⟨u', x, rfl, hout1, hmids1⟩ := scanOut_state1 u h1
  have hrun' : dangerRun ((u' ++ [x]) ++ [y]) = dangerStep 1 y := by
    rw [dangerRun_snoc, h1]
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

private theorem scanStep2 : Targets.ScanStep2 := by
  intro u y rest hne h2
  have hy : y ≠ s0 := hne y (by simp)
  obtain ⟨u', x, rfl, hout1, hmids1⟩ := scanOut_state2 u h2
  have hrun' : dangerRun ((u' ++ [x]) ++ [y]) = dangerStep 2 y := by
    rw [dangerRun_snoc, h2]
  have hout2 : scanOut ((u' ++ [x]) ++ [y]) = scanMids 0 u' ++ [s2, scanLast 2 y] := by
    rw [scanOut_snoc, hmids1, h2, List.append_assoc]; rfl
  have hrev1 : (scanOut (u' ++ [x])).reverse = s2 :: (scanMids 0 u').reverse := by
    rw [hout1, List.reverse_append]; rfl
  have hrev2 : (scanOut ((u' ++ [x]) ++ [y])).reverse =
      scanLast 2 y :: s2 :: (scanMids 0 u').reverse := by
    rw [hout2, List.reverse_append]; rfl
  cases y with
  | s0 => exact absurd rfl hy
  | s1 =>
    refine ⟨3, ?_, ?_⟩
    · simp only [scanCfg, h2, hrun', hrev1, hrev2, dangerStep, scanState, scanLast, scanMid,
        List.headD_cons, List.tail_cons, runP, stepP, coyote, Option.map_some, move,
        Option.bind_some]
      cases rest <;> simp [List.headD, List.tail] <;> omega
    · intro j hj d e hrun
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;>
        (simp only [scanCfg, h2, hrev1, scanState, List.headD_cons, List.tail_cons,
          runP, stepP, coyote, Option.map_some, move, Option.bind_some,
          Option.some.injEq, Prod.mk.injEq, List.length_append, List.length_singleton] at hrun;
         omega)
  | s2 =>
    refine ⟨1, ?_, ?_⟩
    · simp only [scanCfg, h2, hrun', hrev1, hrev2, dangerStep, scanState, scanLast, scanMid,
        List.headD_cons, List.tail_cons, runP, stepP, coyote, Option.map_some, move,
        Option.bind_some]
      cases rest <;> simp [List.headD, List.tail] <;> omega
    · intro j hj d e hrun
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;>
        (simp only [scanCfg, h2, hrev1, scanState, List.headD_cons, List.tail_cons,
          runP, stepP, coyote, Option.map_some, move, Option.bind_some,
          Option.some.injEq, Prod.mk.injEq, List.length_append, List.length_singleton] at hrun;
         omega)

private theorem scanReach : Targets.ScanReach := by
  intro u
  refine reverse_ind (P := fun u => ∀ rest, (∀ z ∈ u, z ≠ s0) → dangerRun u.dropLast ≤ 2 →
      ∃ k, runP k (⟨B, [], (u ++ rest).headD s0, (u ++ rest).tail⟩, 1) =
          some (scanCfg u rest, (u.length : Int) + 1) ∧
        StaysRight k ⟨B, [], (u ++ rest).headD s0, (u ++ rest).tail⟩ 1) ?_ ?_ u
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
      · exact scanStep0 u' y rest hne hd
      · exact scanStep1 u' y rest hne hd
      · exact scanStep2 u' y rest hne hd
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

private theorem aStep_ne_s0 (l r : List Sym) (x : Sym) (p : Int) (hx : x ≠ s0) :
    stepP (⟨A, l, x, r⟩, p) =
      some (match l with
            | [] => ⟨A, [], s0, flipSym x :: r⟩
            | y :: l' => ⟨A, l', y, flipSym x :: r⟩, p - 1) := by
  cases x with
  | s0 => exact absurd rfl hx
  | s1 => cases l <;> rfl
  | s2 => cases l <;> rfl

private theorem aSweepReachesZero (l : List Sym) :
    ∀ (x : Sym) (r : List Sym), x ≠ s0 → (∀ z ∈ l, z ≠ s0) →
      ∃ c, runP (l.length + 1) (⟨A, l, x, r⟩, (l.length : Int) + 1) = some (c, 0) := by
  induction l with
  | nil =>
    intro x r hx _
    refine ⟨⟨A, [], s0, flipSym x :: r⟩, ?_⟩
    simp only [List.length_nil, Int.natCast_zero, Int.zero_add,
      runP, aStep_ne_s0 [] r x 1 hx, Option.bind_some]
    rfl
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
    obtain ⟨c, hc⟩ := ih y (flipSym x :: r) hy hl'
    refine ⟨c, ?_⟩
    show runP (l'.length + 1 + 1) (⟨A, y :: l', x, r⟩, ((y :: l').length : Int) + 1) = some (c, 0)
    rw [runP, hstep, Option.bind_some, hc]

private theorem scanMids_length (u : List Sym) :
    ∀ a, (scanMids a u).length = u.length := by
  induction u with
  | nil => intro _; rfl
  | cons y t ih => intro a; simp [scanMids, ih]

private theorem reachesZero_of_not_dangerous (w : List Sym)
    (hne : ∀ z ∈ w, z ≠ s0) (hnd : ¬ Dangerous w) :
    ∃ m cm, runP m (⟨B, [], w.headD s0, w.tail⟩, 1) = some (cm, 0) := by
  by_cases hle : dangerRun w ≤ 2
  · have hdl : dangerRun w.dropLast ≤ 2 := dangerRun_dropLast_le_two w hle
    obtain ⟨k1, hrun1, _⟩ := scanReach w [] hne hdl
    rw [List.append_nil] at hrun1
    rcases hd : dangerRun w with _ | _ | _ | n
    · -- State 0 at end
      have hout : scanOut w = scanMids 0 w := scanOut_eq_mids_of_zero w hd
      have hlen : (scanOut w).reverse.length = w.length := by
        rw [List.length_reverse, hout, scanMids_length]
      have hzf : ∀ z ∈ (scanOut w).reverse, z ≠ s0 := by
        intro z hz
        rw [List.mem_reverse, hout] at hz
        exact scanMids_ne_s0 w 0 hne z hz
      have hfin0 : ∃ k2 c2, runP k2 (scanCfg w [], (w.length : Int) + 1) = some (c2, 0) := by
        rw [← hlen]
        cases hrev : (scanOut w).reverse with
        | nil =>
          refine ⟨1, ⟨A, [], s0, [s2]⟩, ?_⟩
          simp [scanCfg, hd, scanState, hrev, runP, stepP, coyote, move]
        | cons h l' =>
          rw [hrev] at hzf
          have hh : h ≠ s0 := hzf h (by simp)
          have hl' : ∀ z ∈ l', z ≠ s0 := fun z hz => hzf z (by simp [hz])
          have hstep : runP 1 (scanCfg w [], ((h :: l').length : Int) + 1) =
              some (⟨A, l', h, [s2]⟩, (l'.length : Int) + 1) := by
            simp [scanCfg, hd, scanState, hrev, runP, stepP, coyote, move]
          obtain ⟨c, hc⟩ := aSweepReachesZero l' h [s2] hh hl'
          refine ⟨1 + (l'.length + 1), c, ?_⟩
          rw [runP_add, hstep, Option.bind_some, hc]
      obtain ⟨k2, c2, h2⟩ := hfin0
      exact ⟨k1 + k2, c2, by rw [runP_add, hrun1, Option.bind_some, h2]⟩
    · -- State 1 at end
      obtain ⟨u', x, rfl, hout1, _⟩ := scanOut_state1 w hd
      have hrev : (scanOut (u' ++ [x])).reverse = s0 :: (scanMids 0 u').reverse := by
        rw [hout1, List.reverse_append]; rfl
      have hlen : (scanMids 0 u').reverse.length = u'.length := by
        rw [List.length_reverse, scanMids_length]
      have hzf : ∀ z ∈ (scanMids 0 u').reverse, z ≠ s0 := by
        intro z hz
        rw [List.mem_reverse] at hz
        exact scanMids_ne_s0 u' 0 (fun a ha => hne a (by simp [ha])) z hz
      have h12 : runP 12 (scanCfg (u' ++ [x]) [], ((scanMids 0 u').reverse.length : Int) + 2) =
          some (match (scanMids 0 u').reverse with
                | [] => ⟨A, [], s0, [s2, s1, s1, s2, s2]⟩
                | h :: l' => ⟨A, l', h, [s2, s1, s1, s2, s2]⟩,
                ((scanMids 0 u').reverse.length : Int)) := by
        cases hL : (scanMids 0 u').reverse <;>
          (simp [scanCfg, hd, scanState, hrev, hL, runP, stepP, coyote, move]; try omega)
      -- Run the remaining sweep from step 12
      have hfin : ∃ k2 c2, runP k2 (scanCfg (u' ++ [x]) [], ((u' ++ [x]).length : Int) + 1) =
          some (c2, 0) := by
        have hpeq : ((u' ++ [x]).length : Int) + 1 = ((scanMids 0 u').reverse.length : Int) + 2 := by
          rw [hlen, List.length_append, List.length_singleton]; omega
        rw [hpeq]
        cases hL : (scanMids 0 u').reverse with
        | nil =>
          rw [hL] at h12
          exact ⟨12, ⟨A, [], s0, [s2, s1, s1, s2, s2]⟩, by simpa using h12⟩
        | cons h l' =>
          rw [hL] at h12 hzf
          have hh : h ≠ s0 := hzf h (by simp)
          have hl' : ∀ z ∈ l', z ≠ s0 := fun z hz => hzf z (by simp [hz])
          obtain ⟨c, hc⟩ := aSweepReachesZero l' h [s2, s1, s1, s2, s2] hh hl'
          refine ⟨12 + (l'.length + 1), c, ?_⟩
          rw [runP_add, h12, Option.bind_some]
          simpa [List.length_cons] using hc
      obtain ⟨k2, c2, h2⟩ := hfin
      exact ⟨k1 + k2, c2, by rw [runP_add, hrun1, Option.bind_some, h2]⟩
    · exact absurd hd hnd
    · omega
  · -- Dead prefix
    obtain ⟨u, rest, rfl, hdl, hdu⟩ := first_dead_prefix w (by omega)
    have hneu : ∀ z ∈ u, z ≠ s0 := fun z hz => hne z (by simp [hz])
    obtain ⟨k1, hrun1, _⟩ := scanReach u rest hneu hdl
    -- Since dangerRun u.dropLast ≤ 2 and 2 < dangerRun u and u is zero-free, u = u' ++ [s2] with dangerRun u' = 2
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
    have hu3 : dangerRun (u' ++ [s2]) = 3 := by
      rw [dangerRun_snoc, hu'2]; rfl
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
      obtain ⟨c2, hc2⟩ := aSweepReachesZero (scanMids 0 u').reverse s2 [s2, s2] (by decide) hzf
      refine ⟨k1 + (3 + ((scanMids 0 u').reverse.length + 1)), c2, ?_⟩
      rw [runP_add, hrun1, Option.bind_some, hpeq, runP_add, h3, Option.bind_some, hc2]
    | cons x t =>
      have hx : x ≠ s0 := hne x (by simp)
      have h1 : runP 1 (scanCfg (u' ++ [s2]) (x :: t), ((scanMids 0 u').reverse.length : Int) + 2) =
          some (⟨A, (scanMids 0 u').reverse, s2, flipSym x :: t⟩,
                ((scanMids 0 u').reverse.length : Int) + 1) := by
        cases x with
        | s0 => exact absurd rfl hx
        | s1 => simp [scanCfg, hu3, scanState, hrev, flipSym, runP, stepP, coyote, move]; omega
        | s2 => simp [scanCfg, hu3, scanState, hrev, flipSym, runP, stepP, coyote, move]; omega
      obtain ⟨c2, hc2⟩ := aSweepReachesZero (scanMids 0 u').reverse s2 (flipSym x :: t) (by decide) hzf
      refine ⟨k1 + (1 + ((scanMids 0 u').reverse.length + 1)), c2, ?_⟩
      rw [runP_add, hrun1, Option.bind_some, hpeq, runP_add, h1, Option.bind_some, hc2]

theorem BVisitDanger : Targets.BVisitDanger := by
  intro x r hne k c p hk hstay hB hright hhead
  by_cases hdang : Dangerous (x :: r)
  · exact hdang
  · exfalso
    obtain ⟨m, cm, hm⟩ := reachesZero_of_not_dangerous (x :: r) hne hdang
    simp only [List.headD_cons, List.tail_cons] at hm
    have hp1 : 1 ≤ p := hstay k (Nat.le_refl k) c p hk
    have hstep1 : stepP (c, p) = some (⟨C, s2 :: c.left, s0, []⟩, p + 1) := by
      rcases c with ⟨q, l, y, r'⟩
      simp only at hB hright hhead
      subst hB hright hhead
      rfl
    have hhalt : runP (k + 2) (⟨B, [], x, r⟩, 1) = none := by
      rw [runP_add, hk, Option.bind_some, runP, hstep1, Option.bind_some, runP]
      rfl
    by_cases hmle : m ≤ k
    · have := hstay m hmle cm 0 hm
      omega
    · by_cases hmeq : m = k + 1
      · subst hmeq
        rw [runP_add, hk, Option.bind_some, runP, hstep1, Option.bind_some, runP] at hm
        injection hm with hpair
        have := (Prod.mk.inj hpair).2
        omega
      · have hge : k + 2 ≤ m := by omega
        have hnone := runP_none_mono hge (⟨B, [], x, r⟩, 1) hhalt
        rw [hnone] at hm
        cases hm

end WilyCoyote.Solved
