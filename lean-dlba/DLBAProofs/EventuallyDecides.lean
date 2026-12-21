import DLBAParity.Lemmas
/-!
# DP-008 `EventuallyDecides`

Any property `f : Nat → Prop` that is eventually constant (`∀ n, N ≤ n → (f n ↔ b)`)
is DLBA-decidable by halting.

Construction: a `(N + 2)`-state DLBA:
- States `0 .. N - 1` scan right across `1`s, counting the unary input.
  Upon reading `0` in state `k < N`, the machine halts if `f k` holds, or transitions
  to the non-halting trap state `N + 1` if `¬ f k`.
- State `N` (reached iff `n ≥ N`) halts immediately if `b` holds, or transitions
  to the non-halting trap state `N + 1` if `¬ b`.
- State `N + 1` never halts from any configuration: it bounces right on `.lend`
  and moves left on every `.work` or `.rend` cell.
-/

namespace DLBAParity.Solved

private noncomputable def evMachine (f : Nat → Prop) (N : Nat) (b : Prop) : Machine (N + 2) where
  δ q c :=
    let loopSt : Fin (N + 2) := ⟨N + 1, by omega⟩
    if hlt : q.val < N then
      match c with
      | .work 1 => some (⟨q.val + 1, by omega⟩, .work 1, .R)
      | .work 0 =>
        if @Decidable.decide (f q.val) (Classical.propDecidable _) then none
        else some (loopSt, .work 0, .L)
      | _ => none
    else if heq : q.val = N then
      match c with
      | .work a =>
        if @Decidable.decide b (Classical.propDecidable _) then none
        else some (loopSt, .work a, .L)
      | _ => none
    else
      match c with
      | .lend => some (loopSt, .lend, .R)
      | .rend => some (loopSt, .rend, .L)
      | .work a => some (loopSt, .work a, .L)

private theorem loop_step {f : Nat → Prop} {N : Nat} {b : Prop}
    (c : Config (N + 2)) (hst : c.state = ⟨N + 1, by omega⟩) :
    ∃ c', step (evMachine f N b) c = some c' ∧ c'.state = ⟨N + 1, by omega⟩ := by
  have h1 : ¬ (c.state.val < N) := by rw [hst]; dsimp; omega
  have h2 : ¬ (c.state.val = N) := by rw [hst]; dsimp; omega
  cases hr : read c with
  | lend =>
    have hh : c.head = 0 := by
      simp only [read] at hr
      split at hr
      · assumption
      · split at hr <;> cases hr
    have hle : c.head ≤ c.tape.length := by omega
    refine ⟨⟨⟨N + 1, by omega⟩, c.head + 1, c.tape⟩, ?_, rfl⟩
    simp [step, evMachine, hr, h1, h2, hle]
  | rend =>
    have hne : c.head ≠ 0 := by
      simp only [read] at hr
      split at hr
      · cases hr
      · assumption
    refine ⟨⟨⟨N + 1, by omega⟩, c.head - 1, c.tape⟩, ?_, rfl⟩
    simp [step, evMachine, hr, h1, h2, hne]
  | work a =>
    have hne : c.head ≠ 0 := by
      simp only [read] at hr
      split at hr
      · cases hr
      · assumption
    refine ⟨⟨⟨N + 1, by omega⟩, c.head - 1, c.tape.set (c.head - 1) a⟩, ?_, rfl⟩
    simp [step, evMachine, hr, h1, h2, hne]

private theorem loop_never_halts {f : Nat → Prop} {N : Nat} {b : Prop}
    (c : Config (N + 2)) (hst : c.state = ⟨N + 1, by omega⟩) :
    ∀ t, ¬ HaltsAt (evMachine f N b) c t := by
  have hall : ∀ t c, c.state = ⟨N + 1, by omega⟩ →
      ∃ d, run (evMachine f N b) t c = some d ∧ d.state = ⟨N + 1, by omega⟩ := by
    intro t
    induction t with
    | zero => intro c hc; exact ⟨c, rfl, hc⟩
    | succ t ih =>
      intro c hc
      obtain ⟨c', hstep, hc'⟩ := loop_step (f := f) (b := b) c hc
      obtain ⟨d, hrun, hd⟩ := ih c' hc'
      exact ⟨d, by simp [run, hstep, hrun], hd⟩
  intro t ⟨c', hrt, hnone⟩
  obtain ⟨d, hdt, hd⟩ := hall t c hst
  rw [hrt] at hdt
  cases hdt
  obtain ⟨c'', hstep, _⟩ := loop_step (f := f) (b := b) c' hd
  rw [hnone] at hstep
  cases hstep

private theorem unary_tape_get_lt (n k : Nat) (hk : k < n) :
    (List.replicate n (1 : Fin 2) ++ [0, 0])[k]? = some 1 := by
  rw [List.getElem?_append_left (by simp [hk])]
  simp [hk]

private theorem unary_tape_get_eq (n : Nat) :
    (List.replicate n (1 : Fin 2) ++ [0, 0])[n]? = some 0 := by
  rw [List.getElem?_append_right (by simp)]
  simp

private theorem list_set_eq_self {α : Type} (l : List α) (i : Nat) (x : α)
    (h : l[i]? = some x) : l.set i x = l := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero =>
      simp at h
      subst h
      rfl
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      simp [List.set, ih j h]

private theorem run_count (f : Nat → Prop) (N : Nat) (b : Prop) (n k : Nat)
    (hkN : k ≤ N) (hkn : k ≤ n) :
    run (evMachine f N b) k (unaryInput (N + 2) (by omega) n) =
      some ⟨⟨k, by omega⟩, k + 1, List.replicate n 1 ++ [0, 0]⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := ih (by omega) (by omega)
    rw [run_add (evMachine f N b) k 1, hprev]
    simp only [run, Option.bind_some]
    have hget : (List.replicate n (1 : Fin 2) ++ [0, 0])[k]? = some 1 :=
      unary_tape_get_lt n k (by omega)
    have hread : read (⟨⟨k, by omega⟩, k + 1, List.replicate n 1 ++ [0, 0]⟩ : Config (N + 2)) = .work 1 := by
      simp [read, hget]
    have hset : (List.replicate n (1 : Fin 2) ++ [0, 0]).set k 1 = List.replicate n 1 ++ [0, 0] :=
      list_set_eq_self _ k 1 hget
    have hlt : k < N := by omega
    simp [step, evMachine, hread, hlt, hset]; omega

private theorem not_halts_of_run_loop {f : Nat → Prop} {N : Nat} {b : Prop}
    {c0 cL : Config (N + 2)} {k : Nat}
    (hrun : run (evMachine f N b) k c0 = some cL)
    (hstep : ∃ c', step (evMachine f N b) cL = some c' ∧ c'.state = ⟨N + 1, by omega⟩) :
    ¬ Halts (evMachine f N b) c0 := by
  obtain ⟨c', hc', hst'⟩ := hstep
  intro ⟨t, c_end, hrt, hnone⟩
  by_cases hle : t ≤ k
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
    cases r with
    | zero =>
      simp only [Nat.add_zero] at hr
      subst hr
      rw [hrun] at hrt
      cases hrt
      rw [hc'] at hnone
      cases hnone
    | succ r' =>
      rw [hr, show t + (r' + 1) = (t + 1) + r' by omega, run_add, run_add, hrt] at hrun
      simp [run, hnone] at hrun
  · have hge : k + 1 ≤ t := by omega
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [run_add, run_add, hrun] at hrt
    simp only [run, Option.bind_some, hc'] at hrt
    exact loop_never_halts c' hst' r ⟨c_end, hrt, hnone⟩

theorem EventuallyDecides : DLBAParity.Targets.EventuallyDecides := by
  intro f N b hconst
  refine ⟨N + 2, by omega, evMachine f N b, ?_⟩
  intro n _hn
  by_cases hlt : n < N
  · have hrun := run_count f N b n n (by omega) (Nat.le_refl n)
    let cN : Config (N + 2) := ⟨⟨n, by omega⟩, n + 1, List.replicate n 1 ++ [0, 0]⟩
    have hread : read cN = .work 0 := by
      simp [cN, read]
    constructor
    · intro hhalts
      by_cases hfn : f n
      · exact hfn
      · exfalso
        apply not_halts_of_run_loop hrun
        · refine ⟨⟨⟨N + 1, by omega⟩, n, cN.tape.set n 0⟩, ?_, rfl⟩
          simp [step, evMachine, cN, hread, hlt, hfn]
        · exact hhalts
    · intro hfn
      refine ⟨n, cN, hrun, ?_⟩
      simp [step, evMachine, cN, hread, hlt, hfn]
  · have hge : N ≤ n := by omega
    have hiff : f n ↔ b := hconst n hge
    have hrun := run_count f N b n N (Nat.le_refl N) hge
    let cN : Config (N + 2) := ⟨⟨N, by omega⟩, N + 1, List.replicate n 1 ++ [0, 0]⟩
    have hlt_len : N < (List.replicate n (1 : Fin 2) ++ [0, 0]).length := by simp; omega
    obtain ⟨a, ha⟩ : ∃ a, (List.replicate n (1 : Fin 2) ++ [0, 0])[N]? = some a := by
      rw [List.getElem?_eq_getElem hlt_len]
      exact ⟨_, rfl⟩
    have hread : read cN = .work a := by
      simp [cN, read, ha]
    have hnotlt : ¬ (N < N) := Nat.lt_irrefl N
    constructor
    · intro hhalts
      rw [hiff]
      by_cases hb : b
      · exact hb
      · exfalso
        apply not_halts_of_run_loop hrun
        · refine ⟨⟨⟨N + 1, by omega⟩, N, cN.tape.set N a⟩, ?_, rfl⟩
          simp [step, evMachine, cN, hread, hnotlt, hb]
        · exact hhalts
    · intro hfn
      have hb : b := hiff.mp hfn
      refine ⟨N, cN, hrun, ?_⟩
      simp [step, evMachine, cN, hread, hnotlt, hb]

end DLBAParity.Solved
