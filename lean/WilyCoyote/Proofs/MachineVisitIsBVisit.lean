import WilyCoyote.Targets
import WilyCoyote.Proofs.RunFrame
import WilyCoyote.Proofs.RunFrameBack
/-!
# WC-138 `MachineVisitIsBVisit`

A B-visit in the full machine matches the isolated B-visit: if the head enters cell 1
in state `B` and first returns to cell 0 after `m` more steps, then
`BVisit (c.head :: c.right) e.right`.

The first `m - 1` steps stay on cells `≥ 1`, so `runP_frame_back` and `left_len_run`
identify the isolated configuration at step `m - 1` (with empty `left`), and the final
leftward step onto cell `0` writes the same symbol onto `right` in both runs.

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

private theorem at_det {n : Nat} {c1 c2 : Config} {p1 p2 : Int}
    (h1 : At n c1 p1) (h2 : At n c2 p2) : c1 = c2 ∧ p1 = p2 := by
  unfold At at h1 h2
  rw [h1] at h2
  injection h2 with h
  exact Prod.mk.inj h

private theorem stepP_pos_diff {c c' : Config} {p p' : Int}
    (h : stepP (c, p) = some (c', p')) : p' = p - 1 ∨ p' = p + 1 := by
  unfold stepP at h
  cases hr : coyote c.state c.head with
  | none => simp [hr] at h
  | some r =>
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    cases hd : r.dir <;> rw [hd] at h <;> simp_all

private theorem at_runP {n m : Nat} {c c' : Config} {p p' : Int}
    (h1 : At n c p) (h2 : At (n + m) c' p') : runP m (c, p) = some (c', p') := by
  unfold At at h1 h2
  rw [runP_add, h1, Option.bind_some] at h2
  exact h2

private theorem at_of_runP {n m : Nat} {c c' : Config} {p p' : Int}
    (h1 : At n c p) (h2 : runP m (c, p) = some (c', p')) : At (n + m) c' p' := by
  unfold At at h1 ⊢
  rw [runP_add, h1, Option.bind_some, h2]

private theorem at_prev {n : Nat} {c : Config} {p : Int} (h : At (n + 1) c p) :
    ∃ d q, At n d q ∧ stepP (d, q) = some (c, p) := by
  unfold At at h
  rw [runP_add] at h
  cases hn : runP n (init, 0) with
  | none => simp [hn] at h
  | some dq =>
    rcases dq with ⟨d, q⟩
    simp only [hn, Option.bind_some, runP] at h
    cases hs : stepP (d, q) with
    | none => simp [hs] at h
    | some x =>
      rw [hs] at h
      simp only [Option.bind_some, Option.some.injEq] at h
      subst h
      exact ⟨d, q, hn, hs⟩

private theorem stepP_left_to_zero_strip {q : St} {l : List Sym} {x : Sym} {r : List Sym}
    {e : Config} (h : stepP (⟨q, l, x, r⟩, 1) = some (e, 0)) :
    stepP (⟨q, [], x, r⟩, 1) = some (⟨e.state, [], s0, e.right⟩, 0) := by
  cases q <;> cases x <;> cases l <;>
    simp [stepP, coyote, move] at h ⊢ <;>
    rcases h with ⟨rfl, _⟩ <;> exact ⟨rfl, rfl⟩

theorem MachineVisitIsBVisit : Targets.MachineVisitIsBVisit := by
  intro n c d m e _ hc hB he hstay
  have hmne : m ≠ 0 := by
    intro h0
    subst h0
    have ⟨_, hp⟩ := at_det hc he
    omega
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hmne
  obtain ⟨cprev, pprev, hcprev, hstepPrev⟩ := at_prev (n := n + 1 + m') (by
    simpa [Nat.add_assoc] using he)
  have hpprev_ge : 1 ≤ pprev := hstay m' (by omega) cprev pprev hcprev
  have hpprev_diff := stepP_pos_diff hstepPrev
  have hpprev : pprev = 1 := by omega
  subst hpprev
  have hcEq : c = ⟨B, c.left, c.head, c.right⟩ := by
    rcases c with ⟨q, l, x, r⟩
    simp only at hB
    subst hB; rfl
  have hrunPrev : runP m' (⟨B, c.left, c.head, c.right⟩, 1) = some (cprev, 1) := by
    rw [← hcEq]
    exact at_runP hc hcprev
  have hsafePrev : ∀ j ≤ m', ∀ f q,
      runP j (⟨B, c.left, c.head, c.right⟩, 1) = some (f, q) → 1 ≤ q := by
    intro j hj f q hfq
    rw [← hcEq] at hfq
    exact hstay j (by omega) f q (at_of_runP hc hfq)
  obtain ⟨ciso, hrunIso, hcprevEq, hsafeIso⟩ :=
    runP_frame_back m' B c.head c.right c.left cprev 1 hrunPrev hsafePrev
  have hisoLen : ciso.left.length = 0 := by
    have := left_len_run m' B c.head c.right ciso 1 hrunIso hsafeIso
    simpa using this
  have hisoNil : ciso.left = [] := List.eq_nil_of_length_eq_zero hisoLen
  have hstepIso : stepP (ciso, 1) = some (⟨e.state, [], s0, e.right⟩, 0) := by
    rw [hcprevEq, hisoNil, List.nil_append] at hstepPrev
    have hst := stepP_left_to_zero_strip hstepPrev
    rcases ciso with ⟨q, l, x, r⟩
    simp only at hisoNil
    subst hisoNil
    exact hst
  refine ⟨m' + 1, ⟨e.state, [], s0, e.right⟩, ?_, ?_, rfl⟩
  · simp only [List.headD_cons, List.tail_cons]
    rw [runP_add, hrunIso, Option.bind_some, runP, hstepIso, Option.bind_some, runP]
  · intro j hj f q hfq
    simp only [List.headD_cons, List.tail_cons] at hfq
    exact hsafeIso j (by omega) f q hfq

end WilyCoyote.Solved
