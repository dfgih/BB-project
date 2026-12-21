import DLBAProofs.ChampDecCmp

/-!
# The decider: first scan, small lookup, parity, and the full specification `dm_spec`
-/
namespace DLBAParity.Dec
open List

/-- The lookup of a small row. -/
def sel (b0 b1 b2 b3 : Bool) : Nat → Bool
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | _ => false

/-- What the machine answers on `(n, k)` (`n ≥ 1`). -/
def ans (g : Nat → Nat → Bool) (n k : Nat) : Bool :=
  if n ≤ 3 then (decide (k ≤ 3) && g n k) else (decide (n % 2 = 0) && decide (n = k))

section
variable (g : Nat → Nat → Bool)

abbrev sN0 : Fin 29 := ⟨0, by decide⟩
abbrev sN1 : Fin 29 := ⟨1, by decide⟩
abbrev sN2 : Fin 29 := ⟨2, by decide⟩
abbrev sN3 : Fin 29 := ⟨3, by decide⟩
abbrev sP0 : Fin 29 := ⟨4, by decide⟩
abbrev sP1 : Fin 29 := ⟨5, by decide⟩

/-- The lookup on the second block, for one small row. -/
theorem kphase {k0 k1 k2 k3 : Fin 29} {b0 b1 b2 b3 : Bool}
    (h00 : (dm g).δ k0 (.work 0) = some (yst b0, .work 0, .L))
    (h01 : (dm g).δ k1 (.work 0) = some (yst b1, .work 0, .L))
    (h02 : (dm g).δ k2 (.work 0) = some (yst b2, .work 0, .L))
    (h03 : (dm g).δ k3 (.work 0) = some (yst b3, .work 0, .L))
    (h10 : (dm g).δ k0 (.work 1) = some (k1, .work 1, .R))
    (h11 : (dm g).δ k1 (.work 1) = some (k2, .work 1, .R))
    (h12 : (dm g).δ k2 (.work 1) = some (k3, .work 1, .R))
    (h13 : (dm g).δ k3 (.work 1) = some (yst false, .work 1, .L))
    (A : List (Fin 2)) (k : Nat) :
    HaltsWithWork0 (dm g) ⟨k0, A.length + 1, A ++ replicate k 1 ++ [0, 0]⟩ (bit (sel b0 b1 b2 b3 k)) := by
  have hpos : ∀ j, 0 < (A ++ replicate j (1 : Fin 2) ++ [0, 0]).length := by intro j; simp <;> omega
  have hle : ∀ j i, i ≤ A.length + j → i ≤ (A ++ replicate j (1 : Fin 2) ++ [0, 0]).length := by
    intro j i hi; simp; omega
  match k with
  | 0 =>
    have r := stepL' (dm g) (h := A.length + 1) (h' := A.length) (T := A ++ replicate 0 1 ++ [0, 0])
      (T' := A ++ replicate 0 1 ++ [0, 0]) A [0] h00 rfl (by simp) rfl (by simp)
    exact HaltsWithWork0.pre r (out g b0 _ _ (hle 0 _ (by omega)) (hpos 0))
  | 1 =>
    have r1 := stepR' (dm g) (h := A.length + 1) (h' := A.length + 2) (T := A ++ replicate 1 1 ++ [0, 0])
      (T' := A ++ replicate 1 1 ++ [0, 0]) A [0, 0] h10 rfl (by simp) rfl (by simp)
    have r := stepL' (dm g) (h := A.length + 2) (h' := A.length + 1) (T := A ++ replicate 1 1 ++ [0, 0])
      (T' := A ++ replicate 1 1 ++ [0, 0]) (A ++ [1]) [0] h01 (by simp) (by simp) (by simp) (by simp)
    exact HaltsWithWork0.pre (r1.trans r) (out g b1 _ _ (hle 1 _ (by omega)) (hpos 1))
  | 2 =>
    have r1 := stepR' (dm g) (h := A.length + 1) (h' := A.length + 2) (T := A ++ replicate 2 1 ++ [0, 0])
      (T' := A ++ replicate 2 1 ++ [0, 0]) A [1, 0, 0] h10 rfl (by simp) rfl (by simp)
    have r2 := stepR' (dm g) (h := A.length + 2) (h' := A.length + 3) (T := A ++ replicate 2 1 ++ [0, 0])
      (T' := A ++ replicate 2 1 ++ [0, 0]) (A ++ [1]) [0, 0] h11 (by simp) (by simp) (by simp) (by simp)
    have r := stepL' (dm g) (h := A.length + 3) (h' := A.length + 2) (T := A ++ replicate 2 1 ++ [0, 0])
      (T' := A ++ replicate 2 1 ++ [0, 0]) (A ++ [1, 1]) [0] h02 (by simp) (by simp) (by simp) (by simp)
    exact HaltsWithWork0.pre (r1.trans (r2.trans r)) (out g b2 _ _ (hle 2 _ (by omega)) (hpos 2))
  | 3 =>
    have r1 := stepR' (dm g) (h := A.length + 1) (h' := A.length + 2) (T := A ++ replicate 3 1 ++ [0, 0])
      (T' := A ++ replicate 3 1 ++ [0, 0]) A [1, 1, 0, 0] h10 rfl (by simp) rfl (by simp)
    have r2 := stepR' (dm g) (h := A.length + 2) (h' := A.length + 3) (T := A ++ replicate 3 1 ++ [0, 0])
      (T' := A ++ replicate 3 1 ++ [0, 0]) (A ++ [1]) [1, 0, 0] h11 (by simp) (by simp) (by simp) (by simp)
    have r3 := stepR' (dm g) (h := A.length + 3) (h' := A.length + 4) (T := A ++ replicate 3 1 ++ [0, 0])
      (T' := A ++ replicate 3 1 ++ [0, 0]) (A ++ [1, 1]) [0, 0] h12 (by simp) (by simp) (by simp) (by simp)
    have r := stepL' (dm g) (h := A.length + 4) (h' := A.length + 3) (T := A ++ replicate 3 1 ++ [0, 0])
      (T' := A ++ replicate 3 1 ++ [0, 0]) (A ++ [1, 1, 1]) [0] h03 (by simp) (by simp) (by simp) (by simp)
    exact HaltsWithWork0.pre (r1.trans (r2.trans (r3.trans r))) (out g b3 _ _ (hle 3 _ (by omega)) (hpos 3))
  | j + 4 =>
    have r1 := stepR' (dm g) (h := A.length + 1) (h' := A.length + 2) (T := A ++ replicate (j + 4) 1 ++ [0, 0])
      (T' := A ++ replicate (j + 4) 1 ++ [0, 0]) A (replicate (j + 3) 1 ++ [0, 0]) h10 rfl
      (by simp [replicate_succ]) rfl (by simp [replicate_succ])
    have r2 := stepR' (dm g) (h := A.length + 2) (h' := A.length + 3) (T := A ++ replicate (j + 4) 1 ++ [0, 0])
      (T' := A ++ replicate (j + 4) 1 ++ [0, 0]) (A ++ [1]) (replicate (j + 2) 1 ++ [0, 0]) h11 (by simp)
      (by simp [replicate_succ]) (by simp) (by simp [replicate_succ])
    have r3 := stepR' (dm g) (h := A.length + 3) (h' := A.length + 4) (T := A ++ replicate (j + 4) 1 ++ [0, 0])
      (T' := A ++ replicate (j + 4) 1 ++ [0, 0]) (A ++ [1, 1]) (replicate (j + 1) 1 ++ [0, 0]) h12 (by simp)
      (by simp [replicate_succ]) (by simp) (by simp [replicate_succ])
    have r := stepL' (dm g) (h := A.length + 4) (h' := A.length + 3) (T := A ++ replicate (j + 4) 1 ++ [0, 0])
      (T' := A ++ replicate (j + 4) 1 ++ [0, 0]) (A ++ [1, 1, 1]) (replicate j 1 ++ [0, 0]) h13 (by simp)
      (by simp [replicate_succ]) (by simp) (by simp [replicate_succ])
    exact HaltsWithWork0.pre (r1.trans (r2.trans (r3.trans r))) (out g false _ _ (hle (j + 4) _ (by omega)) (hpos _))

theorem sel_eq (m k : Nat) : sel (g m 0) (g m 1) (g m 2) (g m 3) k = (decide (k ≤ 3) && g m k) := by
  match k with
  | 0 => simp [sel]
  | 1 => simp [sel]
  | 2 => simp [sel]
  | 3 => simp [sel]
  | j + 4 => simp [sel]

theorem hw_cast {s : Fin 29} {h h' : Nat} {T T' : List (Fin 2)} {b : Fin 2}
    (e1 : h = h') (e2 : T = T') (H : HaltsWithWork0 (dm g) ⟨s, h', T'⟩ b) :
    HaltsWithWork0 (dm g) ⟨s, h, T⟩ b := by
  subst e1 e2; exact H

/-- The parity walk over an even block of ones. -/
theorem par2 : ∀ (i : Nat) (A B : List (Fin 2)),
    Reach (dm g) ⟨sP0, A.length + 1, A ++ replicate (2 * i) 1 ++ B⟩
      ⟨sP0, A.length + 1 + 2 * i, A ++ replicate (2 * i) 1 ++ B⟩ := by
  intro i
  induction i with
  | zero => intro A B; simpa using Reach.refl (dm g) _
  | succ i ih =>
    intro A B
    have e : 2 * (i + 1) = 2 * i + 2 := by omega
    have r1 := stepR' (dm g) (s := sP0) (s' := sP1) (h := A.length + 1) (h' := A.length + 2)
      (T := A ++ replicate (2 * (i + 1)) 1 ++ B) (T' := A ++ replicate (2 * (i + 1)) 1 ++ B)
      A (1 :: replicate (2 * i) 1 ++ B) (e_P0_1 g) rfl (by rw [e]; simp [replicate_succ]) rfl
      (by rw [e]; simp [replicate_succ])
    have r2 := stepR' (dm g) (s := sP1) (s' := sP0) (h := A.length + 2) (h' := A.length + 3)
      (T := A ++ replicate (2 * (i + 1)) 1 ++ B) (T' := A ++ replicate (2 * (i + 1)) 1 ++ B)
      (A ++ [1]) (replicate (2 * i) 1 ++ B) (e_P1_1 g) (by simp) (by rw [e]; simp [replicate_succ])
      (by simp) (by rw [e]; simp [replicate_succ])
    have r3 := ih (A ++ [1, 1]) B
    have r3' := Reach.cast r3 (g := A.length + 3) (U := A ++ replicate (2 * (i + 1)) 1 ++ B)
      (g' := A.length + 1 + 2 * (i + 1)) (U' := A ++ replicate (2 * (i + 1)) 1 ++ B)
      (by simp) (by rw [e]; simp [replicate_succ]) (by simp <;> omega) (by rw [e]; simp [replicate_succ])
    exact r1.trans (r2.trans r3')

/-- **The specification**: on `(n, k)` with `n ≥ 1`, `dm g` halts with `ans g n k` on cell 1. -/
theorem dm_spec (n k : Nat) (hn : 1 ≤ n) :
    HaltsWithWork0 (dm g) (pairUnaryInput 29 (by decide) n k) (bit (ans g n k)) := by
  show HaltsWithWork0 (dm g) ⟨sN0, 1, replicate n 1 ++ [0] ++ replicate k 1 ++ [0, 0]⟩ _
  match n, hn with
  | 1, _ =>
    have r1 := stepR' (dm g) (s := sN0) (s' := sN1) (h := 1) (h' := 2)
      (T := replicate 1 1 ++ [0] ++ replicate k 1 ++ [0, 0]) (T' := replicate 1 1 ++ [0] ++ replicate k 1 ++ [0, 0])
      [] (0 :: replicate k 1 ++ [0, 0]) (e_N0_1 g) rfl (by simp) rfl (by simp)
    have r2 := stepR' (dm g) (s := sN1) (s' := ⟨6, by decide⟩) (h := 2) (h' := 3)
      (T := replicate 1 1 ++ [0] ++ replicate k 1 ++ [0, 0]) (T' := replicate 1 1 ++ [0] ++ replicate k 1 ++ [0, 0])
      [1] (replicate k 1 ++ [0, 0]) (e_N1_0 g) rfl (by simp) rfl (by simp)
    have K := kphase g (e_K10_0 g) (e_K11_0 g) (e_K12_0 g) (e_K13_0 g) (e_K10_1 g) (e_K11_1 g) (e_K12_1 g)
      (e_K13_1 g) [1, 0] k
    rw [sel_eq] at K
    have e : ans g 1 k = (decide (k ≤ 3) && g 1 k) := by simp [ans]
    rw [e]
    exact HaltsWithWork0.pre (r1.trans r2) (hw_cast g rfl (by simp) K)
  | 2, _ =>
    have r1 := stepR' (dm g) (s := sN0) (s' := sN1) (h := 1) (h' := 2)
      (T := replicate 2 1 ++ [0] ++ replicate k 1 ++ [0, 0]) (T' := replicate 2 1 ++ [0] ++ replicate k 1 ++ [0, 0])
      [] (1 :: 0 :: replicate k 1 ++ [0, 0]) (e_N0_1 g) rfl (by simp [replicate_succ]) rfl (by simp [replicate_succ])
    have r2 := stepR' (dm g) (s := sN1) (s' := sN2) (h := 2) (h' := 3)
      (T := replicate 2 1 ++ [0] ++ replicate k 1 ++ [0, 0]) (T' := replicate 2 1 ++ [0] ++ replicate k 1 ++ [0, 0])
      [1] (0 :: replicate k 1 ++ [0, 0]) (e_N1_1 g) rfl (by simp [replicate_succ]) rfl (by simp [replicate_succ])
    have r3 := stepR' (dm g) (s := sN2) (s' := ⟨10, by decide⟩) (h := 3) (h' := 4)
      (T := replicate 2 1 ++ [0] ++ replicate k 1 ++ [0, 0]) (T' := replicate 2 1 ++ [0] ++ replicate k 1 ++ [0, 0])
      [1, 1] (replicate k 1 ++ [0, 0]) (e_N2_0 g) rfl (by simp [replicate_succ]) rfl (by simp [replicate_succ])
    have K := kphase g (e_K20_0 g) (e_K21_0 g) (e_K22_0 g) (e_K23_0 g) (e_K20_1 g) (e_K21_1 g) (e_K22_1 g)
      (e_K23_1 g) [1, 1, 0] k
    rw [sel_eq] at K
    have e : ans g 2 k = (decide (k ≤ 3) && g 2 k) := by simp [ans]
    rw [e]
    exact HaltsWithWork0.pre (r1.trans (r2.trans r3)) (hw_cast g rfl (by simp [replicate_succ]) K)
  | 3, _ =>
    have r1 := stepR' (dm g) (s := sN0) (s' := sN1) (h := 1) (h' := 2)
      (T := replicate 3 1 ++ [0] ++ replicate k 1 ++ [0, 0]) (T' := replicate 3 1 ++ [0] ++ replicate k 1 ++ [0, 0])
      [] (1 :: 1 :: 0 :: replicate k 1 ++ [0, 0]) (e_N0_1 g) rfl (by simp [replicate_succ]) rfl (by simp [replicate_succ])
    have r2 := stepR' (dm g) (s := sN1) (s' := sN2) (h := 2) (h' := 3)
      (T := replicate 3 1 ++ [0] ++ replicate k 1 ++ [0, 0]) (T' := replicate 3 1 ++ [0] ++ replicate k 1 ++ [0, 0])
      [1] (1 :: 0 :: replicate k 1 ++ [0, 0]) (e_N1_1 g) rfl (by simp [replicate_succ]) rfl (by simp [replicate_succ])
    have r3 := stepR' (dm g) (s := sN2) (s' := sN3) (h := 3) (h' := 4)
      (T := replicate 3 1 ++ [0] ++ replicate k 1 ++ [0, 0]) (T' := replicate 3 1 ++ [0] ++ replicate k 1 ++ [0, 0])
      [1, 1] (0 :: replicate k 1 ++ [0, 0]) (e_N2_1 g) rfl (by simp [replicate_succ]) rfl (by simp [replicate_succ])
    have r4 := stepR' (dm g) (s := sN3) (s' := ⟨14, by decide⟩) (h := 4) (h' := 5)
      (T := replicate 3 1 ++ [0] ++ replicate k 1 ++ [0, 0]) (T' := replicate 3 1 ++ [0] ++ replicate k 1 ++ [0, 0])
      [1, 1, 1] (replicate k 1 ++ [0, 0]) (e_N3_0 g) rfl (by simp [replicate_succ]) rfl (by simp [replicate_succ])
    have K := kphase g (e_K30_0 g) (e_K31_0 g) (e_K32_0 g) (e_K33_0 g) (e_K30_1 g) (e_K31_1 g) (e_K32_1 g)
      (e_K33_1 g) [1, 1, 1, 0] k
    rw [sel_eq] at K
    have e : ans g 3 k = (decide (k ≤ 3) && g 3 k) := by simp [ans]
    rw [e]
    exact HaltsWithWork0.pre (r1.trans (r2.trans (r3.trans r4))) (hw_cast g rfl (by simp [replicate_succ]) K)
  | m + 4, _ =>
    have T0e : replicate (m + 4) (1 : Fin 2) ++ [0] ++ replicate k 1 ++ [0, 0]
        = [1, 1, 1, 1] ++ replicate m 1 ++ ([0] ++ replicate k 1 ++ [0, 0]) := by
      simp [replicate_succ]
    have r1 := stepR' (dm g) (s := sN0) (s' := sN1) (h := 1) (h' := 2)
      (T := replicate (m + 4) 1 ++ [0] ++ replicate k 1 ++ [0, 0]) (T' := replicate (m + 4) 1 ++ [0] ++ replicate k 1 ++ [0, 0])
      [] ([1, 1, 1] ++ replicate m 1 ++ [0] ++ replicate k 1 ++ [0, 0]) (e_N0_1 g) rfl
      (by rw [T0e]; simp) rfl (by rw [T0e]; simp)
    have r2 := stepR' (dm g) (s := sN1) (s' := sN2) (h := 2) (h' := 3)
      (T := replicate (m + 4) 1 ++ [0] ++ replicate k 1 ++ [0, 0]) (T' := replicate (m + 4) 1 ++ [0] ++ replicate k 1 ++ [0, 0])
      [1] ([1, 1] ++ replicate m 1 ++ [0] ++ replicate k 1 ++ [0, 0]) (e_N1_1 g) rfl
      (by rw [T0e]; simp) rfl (by rw [T0e]; simp)
    have r3 := stepR' (dm g) (s := sN2) (s' := sN3) (h := 3) (h' := 4)
      (T := replicate (m + 4) 1 ++ [0] ++ replicate k 1 ++ [0, 0]) (T' := replicate (m + 4) 1 ++ [0] ++ replicate k 1 ++ [0, 0])
      [1, 1] ([1] ++ replicate m 1 ++ [0] ++ replicate k 1 ++ [0, 0]) (e_N2_1 g) rfl
      (by rw [T0e]; simp) rfl (by rw [T0e]; simp)
    have r4 := stepR' (dm g) (s := sN3) (s' := sP0) (h := 4) (h' := 5)
      (T := replicate (m + 4) 1 ++ [0] ++ replicate k 1 ++ [0, 0]) (T' := replicate (m + 4) 1 ++ [0] ++ replicate k 1 ++ [0, 0])
      [1, 1, 1] (replicate m 1 ++ [0] ++ replicate k 1 ++ [0, 0]) (e_N3_1 g) rfl
      (by rw [T0e]; simp) rfl (by rw [T0e]; simp)
    have r14 := r1.trans (r2.trans (r3.trans r4))
    obtain ⟨i, hi⟩ : ∃ i, m = 2 * i ∨ m = 2 * i + 1 := ⟨m / 2, by omega⟩
    rcases hi with hi | hi
    · subst hi
      have rp := par2 g i [1, 1, 1, 1] ([0] ++ replicate k 1 ++ [0, 0])
      rw [← T0e] at rp
      have r5 := stepL' (dm g) (s := sP0) (s' := sD) (h := [1, 1, 1, 1].length + 1 + 2 * i) (h' := 2 * i + 4)
        (T := replicate (2 * i + 4) 1 ++ [0] ++ replicate k 1 ++ [0, 0])
        (T' := U (2 * i + 4) (0 + 1) k) (replicate (2 * i + 4) 1) (replicate k 1 ++ [0, 0]) (e_P0_0 g)
        (by simp <;> omega) (by simp) (by simp) (by simp [U])
      have C := cmp_main g (2 * i + 4) k 0 (2 * i + 4) (by simp [U] <;> omega)
      have e : ans g (2 * i + 4) k = decide (2 * i + 4 = k) := by
        have hc : ¬ (2 * i + 4 ≤ 3) := by omega
        have : (2 * i + 4) % 2 = 0 := by omega
        simp [ans, hc, this]
      rw [e]
      exact HaltsWithWork0.pre (r14.trans (rp.trans r5)) C
    · subst hi
      have rp := par2 g i [1, 1, 1, 1] (1 :: [0] ++ replicate k 1 ++ [0, 0])
      have T1e : replicate (2 * i + 1 + 4) (1 : Fin 2) ++ [0] ++ replicate k 1 ++ [0, 0]
          = [1, 1, 1, 1] ++ replicate (2 * i) 1 ++ (1 :: [0] ++ replicate k 1 ++ [0, 0]) := by
        rw [T0e]; simp [replicate_succ']
      rw [← T1e] at rp
      have r5 := stepR' (dm g) (s := sP0) (s' := sP1) (h := [1, 1, 1, 1].length + 1 + 2 * i) (h' := 2 * i + 6)
        (T := replicate (2 * i + 1 + 4) 1 ++ [0] ++ replicate k 1 ++ [0, 0])
        (T' := replicate (2 * i + 1 + 4) 1 ++ [0] ++ replicate k 1 ++ [0, 0])
        (replicate (2 * i + 4) 1) ([0] ++ replicate k 1 ++ [0, 0]) (e_P0_1 g)
        (by simp <;> omega) (by simp [replicate_succ']) (by simp <;> omega) (by simp [replicate_succ'])
      have r6 := stepL' (dm g) (s := sP1) (s' := yst false) (h := 2 * i + 6) (h' := 2 * i + 5)
        (T := replicate (2 * i + 1 + 4) 1 ++ [0] ++ replicate k 1 ++ [0, 0])
        (T' := replicate (2 * i + 1 + 4) 1 ++ [0] ++ replicate k 1 ++ [0, 0])
        (replicate (2 * i + 5) 1) (replicate k 1 ++ [0, 0]) (e_P1_0 g)
        (by simp <;> omega) (by simp) (by simp <;> omega) (by simp)
      have o := out g false (2 * i + 5) (replicate (2 * i + 1 + 4) 1 ++ [0] ++ replicate k 1 ++ [0, 0])
        (by simp <;> omega) (by simp <;> omega)
      have e : ans g (2 * i + 1 + 4) k = false := by
        have hc : ¬ (2 * i + 1 + 4 ≤ 3) := by omega
        have : ¬ (2 * i + 1 + 4) % 2 = 0 := by omega
        simp [ans, hc, this]
      rw [e]
      exact HaltsWithWork0.pre (r14.trans (rp.trans (r5.trans r6))) o

end
end DLBAParity.Dec
