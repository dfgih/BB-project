import DLBAProofs.ChampDecMachine

/-!
# The decider: output routine and the comparison rounds
-/
namespace DLBAParity.Dec
open List

/-! ## Step / walk lemmas with the configuration given up to equations -/

theorem stepR' {q : Nat} (M : Machine q) {s s' : Fin q} {a b : Fin 2} (A B : List (Fin 2))
    (hδ : M.δ s (.work a) = some (s', .work b, .R)) {h h' : Nat} {T T' : List (Fin 2)}
    (e1 : h = A.length + 1) (e2 : T = A ++ a :: B) (e3 : h' = A.length + 2) (e4 : T' = A ++ b :: B) :
    Reach M ⟨s, h, T⟩ ⟨s', h', T'⟩ := by
  subst e1 e2 e3 e4; exact Reach.of_step (stepR M A B hδ)

theorem stepL' {q : Nat} (M : Machine q) {s s' : Fin q} {a b : Fin 2} (A B : List (Fin 2))
    (hδ : M.δ s (.work a) = some (s', .work b, .L)) {h h' : Nat} {T T' : List (Fin 2)}
    (e1 : h = A.length + 1) (e2 : T = A ++ a :: B) (e3 : h' = A.length) (e4 : T' = A ++ b :: B) :
    Reach M ⟨s, h, T⟩ ⟨s', h', T'⟩ := by
  subst e1 e2 e3 e4; exact Reach.of_step (stepL M A B hδ)

theorem walkR' {q : Nat} (M : Machine q) {s : Fin q} {a : Fin 2}
    (hδ : M.δ s (.work a) = some (s, .work a, .R)) (k : Nat) (A B : List (Fin 2))
    {h h' : Nat} {T : List (Fin 2)}
    (e1 : h = A.length + 1) (e2 : T = A ++ replicate k a ++ B) (e3 : h' = A.length + 1 + k) :
    Reach M ⟨s, h, T⟩ ⟨s, h', T⟩ := by
  subst e1 e2 e3; exact walkR M hδ k A B

theorem stepRend' {q : Nat} (M : Machine q) {s s' : Fin q} (T : List (Fin 2))
    (hδ : M.δ s .rend = some (s', .rend, .L)) {h h' : Nat}
    (e1 : h = T.length + 1) (e3 : h' = T.length) :
    Reach M ⟨s, h, T⟩ ⟨s', h', T⟩ := by
  subst e1 e3; exact Reach.of_step (stepRend M T hδ)

theorem HaltsWithWork0.pre {q : Nat} {M : Machine q} {c c' : Config q} {b : Fin 2}
    (h : Reach M c c') (h2 : HaltsWithWork0 M c' b) : HaltsWithWork0 M c b := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨t, d, hd, hs, h0⟩ := h2
  exact ⟨k + t, d, by rw [run_add, hk, Option.bind_some, hd], hs, h0⟩

theorem rep2 (z : Nat) (x : Fin 2) : replicate z x ++ [x, x] = x :: x :: replicate z x := by
  induction z with
  | zero => rfl
  | succ z ih => simp [replicate_succ, ih]

section
variable (g : Nat → Nat → Bool)

abbrev sD : Fin 29 := ⟨18, by decide⟩
abbrev sA0 : Fin 29 := ⟨19, by decide⟩
abbrev sA : Fin 29 := ⟨20, by decide⟩
abbrev sB : Fin 29 := ⟨21, by decide⟩
abbrev sC : Fin 29 := ⟨22, by decide⟩
abbrev sE : Fin 29 := ⟨23, by decide⟩

/-- The output routine: from `Y_b` anywhere on a non-empty tape, halt with `bit b` on cell 1. -/
theorem out (b : Bool) (h : Nat) (T : List (Fin 2)) (hh : h ≤ T.length) (hT : 0 < T.length) :
    HaltsWithWork0 (dm g) ⟨yst b, h, T⟩ (bit b) := by
  cases b
  · exact output (dm g) 0 (e_Y0_0 g) (e_Y0_1 g) (e_Y0_l g) (e_W0_0 g) (e_W0_1 g) (e_Z_l g) h T hh hT
  · exact output (dm g) 1 (e_Y1_0 g) (e_Y1_1 g) (e_Y1_l g) (e_W1_0 g) (e_W1_1 g) (e_Z_l g) h T hh hT

theorem out0 (h : Nat) (T : List (Fin 2)) (hh : h ≤ T.length) (hT : 0 < T.length) :
    HaltsWithWork0 (dm g) ⟨⟨24, by decide⟩, h, T⟩ 0 := out g false h T hh hT

/-- The two blocks after some rounds: `a` ones, `z` zeros, `b` ones, two blanks. -/
def U (a z b : Nat) : List (Fin 2) := replicate a 1 ++ replicate z 0 ++ replicate b 1 ++ [0, 0]

theorem U_length (a z b : Nat) : (U a z b).length = a + z + b + 2 := by
  simp [U]; omega

theorem toA0 (T : List (Fin 2)) (h : Nat) (hh : h ≤ T.length) :
    Reach (dm g) ⟨sD, h, T⟩ ⟨sA0, 1, T⟩ :=
  (walkL_any (dm g) (e_D_0 g) (e_D_1 g) T h hh).trans (Reach.of_step (stepLend _ T (e_D_l g)))

/-- One round: blank the last one of the first block and the first one of the second. -/
theorem round (a z b h : Nat) (hh : h ≤ (U (a + 1) (z + 1) (b + 1)).length) :
    Reach (dm g) ⟨sD, h, U (a + 1) (z + 1) (b + 1)⟩ ⟨sD, a + z + 2, U a (z + 3) b⟩ := by
  have r1 := toA0 g _ h hh
  have r2 := stepR' (dm g) (s := sA0) (s' := sA) (h := 1) (h' := 2) (T := U (a + 1) (z + 1) (b + 1))
    (T' := U (a + 1) (z + 1) (b + 1)) [] (replicate a 1 ++ replicate (z + 1) 0 ++ replicate (b + 1) 1 ++ [0, 0])
    (e_A0_1 g) (by simp) (by simp [U, replicate_succ, rep2]) (by simp) (by simp [U, replicate_succ, rep2])
  have r3 := walkR' (dm g) (s := sA) (h := 2) (h' := a + 2) (T := U (a + 1) (z + 1) (b + 1)) (e_A_1 g) a [1]
    (replicate (z + 1) 0 ++ replicate (b + 1) 1 ++ [0, 0]) (by simp) (by simp [U, replicate_succ, rep2]) (by simp <;> omega)
  have r4 := stepL' (dm g) (s := sA) (s' := sB) (h := a + 2) (h' := a + 1) (T := U (a + 1) (z + 1) (b + 1))
    (T' := U (a + 1) (z + 1) (b + 1)) (replicate (a + 1) 1) (replicate z 0 ++ replicate (b + 1) 1 ++ [0, 0])
    (e_A_0 g) (by simp) (by simp [U, replicate_succ, rep2]) (by simp) (by simp [U, replicate_succ, rep2])
  have r5 := stepR' (dm g) (s := sB) (s' := sC) (h := a + 1) (h' := a + 2) (T := U (a + 1) (z + 1) (b + 1))
    (T' := U a (z + 2) (b + 1)) (replicate a 1) (replicate (z + 1) 0 ++ replicate (b + 1) 1 ++ [0, 0])
    (e_B_1 g) (by simp) (by simp [U, replicate_succ']) (by simp) (by simp [U, replicate_succ, rep2])
  have r6 := walkR' (dm g) (s := sC) (h := a + 2) (h' := a + z + 3) (T := U a (z + 2) (b + 1)) (e_C_0 g) (z + 1)
    (replicate a 1 ++ [0]) (replicate (b + 1) 1 ++ [0, 0]) (by simp) (by simp [U, replicate_succ, rep2]) (by simp <;> omega)
  have r7 := stepL' (dm g) (s := sC) (s' := sD) (h := a + z + 3) (h' := a + z + 2) (T := U a (z + 2) (b + 1))
    (T' := U a (z + 3) b) (replicate a 1 ++ replicate (z + 2) 0) (replicate b 1 ++ [0, 0])
    (e_C_1 g) (by simp <;> omega) (by simp [U, replicate_succ, rep2]) (by simp <;> omega)
    (by simp [U, replicate_succ'])
  exact r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans r7)))))

/-- The comparison: from `D` anywhere on `U a (z+1) b`, the machine halts with `[a = b]` on cell 1. -/
theorem cmp_main : ∀ (a b z h : Nat), h ≤ (U a (z + 1) b).length →
    HaltsWithWork0 (dm g) ⟨sD, h, U a (z + 1) b⟩ (bit (decide (a = b))) := by
  intro a
  induction a with
  | zero =>
    intro b z h hh
    have r1 := toA0 g _ h hh
    cases b with
    | zero =>
      have r2 := stepR' (dm g) (s := sA0) (s' := sE) (h := 1) (h' := 2) (T := U 0 (z + 1) 0)
        (T' := U 0 (z + 1) 0) [] (replicate z 0 ++ [0, 0])
        (e_A0_0 g) (by simp) (by simp [U, replicate_succ, rep2]) (by simp) (by simp [U, replicate_succ, rep2])
      have r3 := walkR' (dm g) (s := sE) (h := 2) (h' := z + 4) (T := U 0 (z + 1) 0) (e_E_0 g) (z + 2) [0]
        [] (by simp) (by simp [U, replicate_succ, rep2]) (by simp <;> omega)
      have r4 := stepRend' (dm g) (s := sE) (s' := yst true) (U 0 (z + 1) 0) (e_E_r g)
        (h := z + 4) (h' := z + 3) (by simp [U] <;> omega) (by simp [U] <;> omega)
      have o := out g true (z + 3) (U 0 (z + 1) 0) (by simp [U] <;> omega) (by simp [U] <;> omega)
      exact HaltsWithWork0.pre (r1.trans (r2.trans (r3.trans r4))) o
    | succ b =>
      have r2 := stepR' (dm g) (s := sA0) (s' := sE) (h := 1) (h' := 2) (T := U 0 (z + 1) (b + 1))
        (T' := U 0 (z + 1) (b + 1)) [] (replicate z 0 ++ replicate (b + 1) 1 ++ [0, 0])
        (e_A0_0 g) (by simp) (by simp [U, replicate_succ, rep2]) (by simp) (by simp [U, replicate_succ, rep2])
      have r3 := walkR' (dm g) (s := sE) (h := 2) (h' := z + 2) (T := U 0 (z + 1) (b + 1)) (e_E_0 g) z [0]
        (replicate (b + 1) 1 ++ [0, 0]) (by simp) (by simp [U, replicate_succ, rep2]) (by simp <;> omega)
      have r4 := stepL' (dm g) (s := sE) (s' := yst false) (h := z + 2) (h' := z + 1) (T := U 0 (z + 1) (b + 1))
        (T' := U 0 (z + 1) (b + 1)) (replicate (z + 1) 0) (replicate b 1 ++ [0, 0])
        (e_E_1 g) (by simp) (by simp [U, replicate_succ, rep2]) (by simp) (by simp [U, replicate_succ, rep2])
      have o := out g false (z + 1) (U 0 (z + 1) (b + 1)) (by simp [U] <;> omega) (by simp [U] <;> omega)
      have e : decide (0 = b + 1) = false := by simp
      rw [e]
      exact HaltsWithWork0.pre (r1.trans (r2.trans (r3.trans r4))) o
  | succ a ih =>
    intro b z h hh
    cases b with
    | zero =>
      have r1 := toA0 g _ h hh
      have r2 := stepR' (dm g) (s := sA0) (s' := sA) (h := 1) (h' := 2) (T := U (a + 1) (z + 1) 0)
        (T' := U (a + 1) (z + 1) 0) [] (replicate a 1 ++ replicate (z + 1) 0 ++ [0, 0])
        (e_A0_1 g) (by simp) (by simp [U, replicate_succ, rep2]) (by simp) (by simp [U, replicate_succ, rep2])
      have r3 := walkR' (dm g) (s := sA) (h := 2) (h' := a + 2) (T := U (a + 1) (z + 1) 0) (e_A_1 g) a [1]
        (replicate (z + 1) 0 ++ [0, 0]) (by simp) (by simp [U, replicate_succ, rep2]) (by simp <;> omega)
      have r4 := stepL' (dm g) (s := sA) (s' := sB) (h := a + 2) (h' := a + 1) (T := U (a + 1) (z + 1) 0)
        (T' := U (a + 1) (z + 1) 0) (replicate (a + 1) 1) (replicate z 0 ++ [0, 0])
        (e_A_0 g) (by simp) (by simp [U, replicate_succ, rep2]) (by simp) (by simp [U, replicate_succ, rep2])
      have r5 := stepR' (dm g) (s := sB) (s' := sC) (h := a + 1) (h' := a + 2) (T := U (a + 1) (z + 1) 0)
        (T' := U a (z + 2) 0) (replicate a 1) (replicate (z + 1) 0 ++ [0, 0])
        (e_B_1 g) (by simp) (by simp [U, replicate_succ']) (by simp) (by simp [U, replicate_succ, rep2])
      have r6 := walkR' (dm g) (s := sC) (h := a + 2) (h' := a + z + 5) (T := U a (z + 2) 0) (e_C_0 g) (z + 3)
        (replicate a 1 ++ [0]) [] (by simp) (by simp [U, replicate_succ, rep2]) (by simp <;> omega)
      have r7 := stepRend' (dm g) (s := sC) (s' := yst false) (U a (z + 2) 0) (e_C_r g)
        (h := a + z + 5) (h' := a + z + 4) (by simp [U] <;> omega) (by simp [U] <;> omega)
      have o := out g false (a + z + 4) (U a (z + 2) 0) (by simp [U] <;> omega) (by simp [U] <;> omega)
      have e : decide (a + 1 = 0) = false := by simp
      rw [e]
      exact HaltsWithWork0.pre (r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans r7)))))) o
    | succ b =>
      have r := round g a z b h hh
      have i := ih b (z + 2) (a + z + 2) (by simp [U] <;> omega)
      have e : decide (a + 1 = b + 1) = decide (a = b) := by simp
      rw [e]
      exact HaltsWithWork0.pre r i

end
end DLBAParity.Dec
