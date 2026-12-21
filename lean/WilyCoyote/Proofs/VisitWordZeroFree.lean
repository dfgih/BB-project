import WilyCoyote.Targets
/-!
# WC-131 `VisitWordZeroFree`

The visit word of any zero-free word is zero-free.

By induction on `w` in `visitAux a w`, every emitted symbol is either a literal `s1`/`s2`,
a `flipSym (scanMid a y)` (which preserves `≠ s0`), a `flipSym (scanLast a y)` in a branch
where `dangerStep a y ≠ 1` (so `scanLast a y ≠ s0`), or an element of the zero-free tail.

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

private theorem scanLast_ne_s0_of_ne_one (a : Nat) (y : Sym)
    (hy : y ≠ s0) (h1 : dangerStep a y ≠ 1) : scanLast a y ≠ s0 := by
  rcases a with _ | _ | _ | a <;> cases y <;> simp_all [dangerStep, scanLast, scanMid, flipSym]

private theorem visitAux_zeroFree (w : List Sym) :
    ∀ a, (∀ z ∈ w, z ≠ s0) → ∀ z ∈ visitAux a w, z ≠ s0 := by
  induction w with
  | nil =>
    intro a _ z hz
    simp only [visitAux, List.mem_singleton] at hz
    subst hz
    decide
  | cons y rest ih =>
    intro a hne z hz
    have hy : y ≠ s0 := hne y (by simp)
    have hrest : ∀ u ∈ rest, u ≠ s0 := fun u hu => hne u (by simp [hu])
    unfold visitAux at hz
    cases rest with
    | nil =>
      match hd : dangerStep a y with
      | 0 =>
        rw [hd] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact flipSym_ne_s0 (scanLast_ne_s0_of_ne_one a y hy (by omega))
        · decide
      | 1 =>
        rw [hd] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl <;> decide
      | 2 =>
        rw [hd] at hz
        cases hz
      | n + 3 =>
        rw [hd] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl
        · exact flipSym_ne_s0 (scanLast_ne_s0_of_ne_one a y hy (by omega))
        · decide
        · decide
    | cons x t =>
      match hd : dangerStep a y with
      | 0 =>
        rw [hd] at hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact flipSym_ne_s0 (scanMid_ne_s0 a hy)
        · exact ih 0 hrest z hz
      | 1 =>
        rw [hd] at hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact flipSym_ne_s0 (scanMid_ne_s0 a hy)
        · exact ih 1 hrest z hz
      | 2 =>
        rw [hd] at hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact flipSym_ne_s0 (scanMid_ne_s0 a hy)
        · exact ih 2 hrest z hz
      | n + 3 =>
        rw [hd] at hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · exact flipSym_ne_s0 (scanLast_ne_s0_of_ne_one a y hy (by omega))
        · exact flipSym_ne_s0 (hrest x (by simp))
        · exact hrest z (by simp [hz])

theorem VisitWordZeroFree : Targets.VisitWordZeroFree :=
  fun w hne => visitAux_zeroFree w 0 hne

end WilyCoyote.Solved
