import DLBAParity.Lemmas
import DLBAParity.Targets

/-!
# Work0 counter machine

For `ans : Nat → Fin 2` and `N`, a machine with `N + 5` states that halts on `unaryInput n` with
`ans (min n N)` in the first work cell (`wm_spec`). Used for DP-034 and DP-035.
Written by Claude (Anthropic) agents for a user, see the pull request.
-/

open DLBAParity

namespace DP034

/-- Counter machine writing `ans (min n N)` on the first work cell. -/
def wm (ans : Nat → Fin 2) (N : Nat) : Machine (N + 5) where
  δ q c :=
    if hq : q.val < N then
      match c with
      | .work 1 => some (⟨q.val + 1, by omega⟩, .work 1, .R)
      | .work 0 => some (⟨N + 1 + (ans q.val).val, by have := (ans q.val).isLt; omega⟩, .work 0, .L)
      | _ => none
    else if q.val = N then
      match c with
      | .work a => some (⟨N + 1 + (ans N).val, by have := (ans N).isLt; omega⟩, .work a, .L)
      | _ => none
    else if hq3 : q.val < N + 3 then
      match c with
      | .work a => some (q, .work a, .L)
      | .lend => some (⟨q.val + 2, by omega⟩, .lend, .R)
      | .rend => none
    else
      match c with
      | .work _ => some (q, .work ⟨q.val - (N + 3), by have := q.isLt; omega⟩, .L)
      | _ => none

theorem list_set_eq_self {α : Type} (l : List α) (i : Nat) (x : α)
    (h : l[i]? = some x) : l.set i x = l := by
  induction l generalizing i with
  | nil => simp at h
  | cons a t ih =>
    cases i with
    | zero => simp at h; subst h; rfl
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      simp [List.set, ih j h]

theorem tape_get_lt (n k : Nat) (hk : k < n) :
    (List.replicate n (1 : Fin 2) ++ [0, 0])[k]? = some 1 := by
  rw [List.getElem?_append_left (by simp [hk])]
  simp [hk]

theorem tape_get_eq (n : Nat) :
    (List.replicate n (1 : Fin 2) ++ [0, 0])[n]? = some 0 := by
  rw [List.getElem?_append_right (by simp)]
  simp

theorem run_count (ans : Nat → Fin 2) (N n k : Nat) (hkN : k ≤ N) (hkn : k ≤ n) :
    run (wm ans N) k (unaryInput (N + 5) (by omega) n) =
      some ⟨⟨k, by omega⟩, k + 1, List.replicate n 1 ++ [0, 0]⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run_add (wm ans N) k 1, ih (by omega) (by omega)]
    simp only [run, Option.bind_some]
    have hget := tape_get_lt n k (by omega)
    have hread : DLBAParity.read (⟨⟨k, by omega⟩, k + 1, List.replicate n 1 ++ [0, 0]⟩ : Config (N + 5)) = .work 1 := by
      simp [DLBAParity.read, hget]
    have hset := list_set_eq_self _ k 1 hget
    have hlt : k < N := by omega
    simp [step, wm, hread, hlt, hset]
    omega

/-- The back walk: in a back state, `j` steps from head `j` reach head `0`. -/
theorem run_back (ans : Nat → Fin 2) (N : Nat) (x : Fin 2) (T : List (Fin 2)) :
    ∀ j, j ≤ T.length →
      run (wm ans N) j ⟨⟨N + 1 + x.val, by have := x.isLt; omega⟩, j, T⟩ =
        some ⟨⟨N + 1 + x.val, by have := x.isLt; omega⟩, 0, T⟩ := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hlt : j < T.length := by omega
    have hget : T[j]? = some T[j] := List.getElem?_eq_getElem hlt
    have hread : DLBAParity.read (⟨⟨N + 1 + x.val, by have := x.isLt; omega⟩, j + 1, T⟩ : Config (N + 5)) = .work T[j] := by
      simp [DLBAParity.read, hget]
    have hset := list_set_eq_self T j T[j] hget
    have h1 : ¬ (N + 1 + x.val < N) := by omega
    have h2 : ¬ (N + 1 + x.val = N) := by omega
    have h3 : N + 1 + x.val < N + 3 := by have := x.isLt; omega
    have hs : step (wm ans N) ⟨⟨N + 1 + x.val, by have := x.isLt; omega⟩, j + 1, T⟩ =
        some ⟨⟨N + 1 + x.val, by have := x.isLt; omega⟩, j, T⟩ := by
      simp [step, wm, hread, h1, h2, h3, hset]
    show (step _ _).bind _ = _
    rw [hs, Option.bind_some, ih (by omega)]

/-- From the back state at head 0: two steps then halt, cell 1 = x. -/
theorem finish (ans : Nat → Fin 2) (N : Nat) (x : Fin 2) (T : List (Fin 2)) (hT : 0 < T.length) :
    HaltsWithWork0 (wm ans N) ⟨⟨N + 1 + x.val, by have := x.isLt; omega⟩, 0, T⟩ x := by
  have hx := x.isLt
  have h1 : ¬ (N + 1 + x.val < N) := by omega
  have h2 : ¬ (N + 1 + x.val = N) := by omega
  have h3 : N + 1 + x.val < N + 3 := by omega
  have g1 : ¬ (N + 1 + x.val + 2 < N) := by omega
  have g2 : ¬ (N + 1 + x.val + 2 = N) := by omega
  have g3 : ¬ (N + 1 + x.val + 2 < N + 3) := by omega
  have hget : T[0]? = some T[0] := List.getElem?_eq_getElem hT
  have hxv : (⟨N + 1 + x.val + 2 - (N + 3), by omega⟩ : Fin 2) = x := by
    apply Fin.ext; simp
  refine ⟨2, ⟨⟨N + 1 + x.val + 2, by omega⟩, 0, T.set 0 x⟩, ?_, ?_, ?_⟩
  · have hr0 : DLBAParity.read (⟨⟨N + 1 + x.val, by omega⟩, 0, T⟩ : Config (N + 5)) = .lend := by simp [DLBAParity.read]
    have hr1 : DLBAParity.read (⟨⟨N + 1 + x.val + 2, by omega⟩, 1, T⟩ : Config (N + 5)) = .work T[0] := by
      simp [DLBAParity.read, hget]
    have s1 : step (wm ans N) ⟨⟨N + 1 + x.val, by omega⟩, 0, T⟩ =
        some ⟨⟨N + 1 + x.val + 2, by omega⟩, 1, T⟩ := by
      simp [step, wm, hr0, h1, h2, h3]
    have s2 : step (wm ans N) ⟨⟨N + 1 + x.val + 2, by omega⟩, 1, T⟩ =
        some ⟨⟨N + 1 + x.val + 2, by omega⟩, 0, T.set 0 x⟩ := by
      simp [step, wm, hr1, g1, g2, g3]
    show (step _ _).bind _ = _
    rw [s1, Option.bind_some]
    show (step _ _).bind _ = _
    rw [s2]; rfl
  · have hr : DLBAParity.read (⟨⟨N + 1 + x.val + 2, by omega⟩, 0, T.set 0 x⟩ : Config (N + 5)) = .lend := by simp [DLBAParity.read]
    simp [step, wm, hr, g1, g2, g3]
  · cases T with
    | nil => simp at hT
    | cons a t => simp

/-- Generic: the machine writes `ans (min n N)`. -/
theorem wm_spec (ans : Nat → Fin 2) (N n : Nat) :
    HaltsWithWork0 (wm ans N) (unaryInput (N + 5) (by omega) n) (ans (min n N)) := by
  let m := min n N
  let T := List.replicate n (1 : Fin 2) ++ [0, 0]
  have hTlen : T.length = n + 2 := by simp [T]
  have hrun := run_count ans N n m (Nat.min_le_right _ _) (Nat.min_le_left _ _)
  obtain ⟨a, ha⟩ : ∃ a, T[m]? = some a := ⟨T[m]'(by omega), List.getElem?_eq_getElem _⟩
  have hread : DLBAParity.read (⟨⟨m, by omega⟩, m + 1, T⟩ : Config (N + 5)) = .work a := by
    simp [DLBAParity.read, ha]
  have hset := list_set_eq_self T m a ha
  have hturn : step (wm ans N) ⟨⟨m, by omega⟩, m + 1, T⟩ =
      some ⟨⟨N + 1 + (ans m).val, by have := (ans m).isLt; omega⟩, m, T⟩ := by
    by_cases hlt : m < N
    · have hmn : m = n := by omega
      have ha0 : a = 0 := by
        rw [show m = n from hmn] at ha
        rw [tape_get_eq n] at ha
        exact (Option.some.inj ha).symm
      subst ha0
      simp [step, wm, hread, hlt, hset]
    · have hmN : m = N := by omega
      simp only [step, wm, hread, hlt, dite_false]
      simp [hmN]
      rw [← hmN]; exact hset
  obtain ⟨t, c', hr, hs, h0⟩ := finish ans N (ans m) T (by omega)
  refine ⟨m + 1 + m + t, c', ?_, hs, h0⟩
  have hrunT : run (wm ans N) m (unaryInput (N + 5) (by omega) n) =
      some ⟨⟨m, by omega⟩, m + 1, T⟩ := hrun
  have h1 : run (wm ans N) 1 ⟨⟨m, by omega⟩, m + 1, T⟩ =
      some ⟨⟨N + 1 + (ans m).val, by have := (ans m).isLt; omega⟩, m, T⟩ := by
    show (step _ _).bind (run _ 0) = _
    rw [hturn]; rfl
  rw [run_add, run_add, run_add (wm ans N) m 1, hrunT, Option.bind_some, h1, Option.bind_some,
    run_back ans N (ans m) T m (by omega), Option.bind_some]
  exact hr

end DP034
