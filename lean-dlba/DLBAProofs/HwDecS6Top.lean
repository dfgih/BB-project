import DLBAProofs.HwDecS6Code

/-!
# S6U top level on the compiled machine `CM`: n ≥ 7 decided completely; n ≤ 6 dispatched to the chain placeholders.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4 DLBAParity.HwDec6.Raw

theorem out0' (n R : Nat) (C D : List (Fin 2)) (hne : C ++ D ≠ []) :
    ∃ T', Reach CM ⟨RS rO0, C.length, C ++ D⟩ ⟨RS rZ, 0, 0 :: T'⟩ ∧ step CM ⟨RS rZ, 0, 0 :: T'⟩ = none :=
  out0 C D hne

/-- **n ≥ 7 on `CM`**: given the lower bound for small `R`, the compiled machine halts with `1` on the first
cell iff `HaltsWithin n R`. -/
theorem cm_big (hHB : Targets.HaltBound)
    (hLB : ∀ n, 7 ≤ n → ∀ R, R < 2 ^ (n + 4) + 2 * n + 11 → ¬ HaltsWithin n R) (n R : Nat) (hn : 7 ≤ n) :
    ∃ a T', Reach CM ⟨dsS 0, 1, Iin n R⟩ ⟨RS rZ, 0, a :: T'⟩ ∧ step CM ⟨RS rZ, 0, a :: T'⟩ = none ∧
      (a = 1 ↔ HaltsWithin n R) := by
  have zero_case : ∀ C D, C ++ D ≠ [] → R < 2 ^ (n + 4) + 2 * n + 11 →
      Reach CM ⟨dsS 0, 1, Iin n R⟩ ⟨RS rO0, C.length, C ++ D⟩ →
      ∃ a T', Reach CM ⟨dsS 0, 1, Iin n R⟩ ⟨RS rZ, 0, a :: T'⟩ ∧ step CM ⟨RS rZ, 0, a :: T'⟩ = none ∧
        (a = 1 ↔ HaltsWithin n R) := by
    intro C D hne hR r
    obtain ⟨T', r2, hs⟩ := out0 C D hne
    exact ⟨0, T', r.trans r2, hs, ⟨fun h => absurd h (by decide), fun h => absurd h (hLB n hn R hR)⟩⟩
  rcases Nat.eq_zero_or_pos R with rfl | hR1
  · have r := (p_entry n 0 hn).1 rfl
    refine zero_case (List.replicate n 1 ++ [0]) [0, 0] (by simp) (by have := Nat.one_le_two_pow (n := n + 4); omega) ?_
    exact Reach.cast r rfl rfl (by simp) (by simp [Iin])
  · have r1 := (p_entry n R hn).2 hR1
    obtain ⟨H1, H2⟩ := p_main n R hn hR1
    rcases Nat.lt_or_ge R (2 ^ (n + 4) + 2 * n + 11) with hlt | hge
    · obtain ⟨C, D, r2, hne⟩ := H2 hlt
      exact zero_case C D hne hlt (r1.trans r2)
    · have r2 := H1 hge
      have r3 := build n R hn hge
      have hF := F_le n hn
      have e3 : 3 * n = (3 * n - 1) + 1 := by omega
      rw [e3] at r3
      obtain ⟨a, T', r4, hs, hiff⟩ := bf hHB (n := n) (by omega) n (by omega) (R - (16 * (n * n) + 112 * n + 30))
        (16 * (n * n) + 112 * n + 30) (3 * n - 1) (by omega) (by rw [← e3]; exact p0_lt n hn)
        (by rw [← e3]; exact hK_le n hn)
      refine ⟨a, T', r1.trans (r2.trans (r3.trans r4)), hs, ?_⟩
      rw [hiff, show R - (16 * (n * n) + 112 * n + 30) + (16 * (n * n) + 112 * n + 30) = R by omega]

/-- The chain placeholders of `CM` (raw states without entries). -/
def chS (n : Nat) : Fin m := [rCH1, rCH2, rCH3, rCH4, rCH5, rCH6].getD (n - 1) rCH1

theorem ds_zero : ∀ n, 1 ≤ n → n ≤ 6 → CM.δ (dsS n) (.work 0) = some (RS (chS n), .work 0, .R)
  | 1, _, _ => rawR (by decide) | 2, _, _ => rawR (by decide) | 3, _, _ => rawR (by decide)
  | 4, _, _ => rawR (by decide) | 5, _, _ => rawR (by decide) | 6, _, _ => rawR (by decide)
  | 0, h, _ => absurd h (by omega)
  | k + 7, _, h => absurd h (by omega)

theorem chS_none : ∀ n, 1 ≤ n → n ≤ 6 → ∀ c, CM.δ (RS (chS n)) c = none := by
  intro n h1 h6 c
  apply comp_raw_none
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (cases c with
     | lend => decide
     | rend => decide
     | work a => revert a; decide)

/-- **n ≤ 6 on `CM`**: dispatch to the placeholder, head on the first cell of the R-block. -/
theorem cm_small (n R : Nat) (h1 : 1 ≤ n) (h6 : n ≤ 6) :
    Reach CM ⟨dsS 0, 1, Iin n R⟩ ⟨RS (chS n), n + 2, Iin n R⟩ := by
  have l := ladderR CM dsS 7 ds_one [] (0 :: (List.replicate R 1 ++ [0, 0])) n (by omega)
  have s := stepR CM (List.replicate n 1) (List.replicate R 1 ++ [0, 0]) (ds_zero n h1 h6)
  have eI : Iin n R = List.replicate n 1 ++ 0 :: (List.replicate R 1 ++ [0, 0]) := by simp [Iin]
  rw [eI]
  have l' : Reach CM ⟨dsS 0, 1, List.replicate n 1 ++ 0 :: (List.replicate R 1 ++ [0, 0])⟩
      ⟨dsS n, n + 1, List.replicate n 1 ++ 0 :: (List.replicate R 1 ++ [0, 0])⟩ :=
    Reach.cast l (by simp) (by simp) (by simp; omega) (by simp)
  have s' : Reach CM ⟨dsS n, n + 1, List.replicate n 1 ++ 0 :: (List.replicate R 1 ++ [0, 0])⟩
      ⟨RS (chS n), n + 2, List.replicate n 1 ++ 0 :: (List.replicate R 1 ++ [0, 0])⟩ :=
    Reach.cast (Reach.of_step s) (by simp) rfl (by simp) rfl
  exact l'.trans s'

end DLBAParity.HwDec6.Loop

/-!
# S6U final: the compiled machine `CM` ⊕ six threshold chains (n ≤ 6), state 0 = dispatch start.
DP-038 (`HaltsWithinWork0DeciderUnary`) from `HaltBound`, BB values for n ≤ 6 and a lower bound for n ≥ 7.
-/
namespace DLBAParity.HwDec6.Final
open DLBAParity DLBAParity.HwDec6 DLBAParity.HwDec4 DLBAParity.HwDec6.Loop DLBAParity.HwDec6.Xfer DLBAParity.HwDec6.Chain

abbrev S : Nat := (encSt p m).size
theorem hS : 0 < S := Nat.lt_of_le_of_lt (Nat.zero_le _) (dsS 0).isLt

def sw (i : Fin S) : Fin S := if i = dsS 0 then ⟨0, hS⟩ else if i.val = 0 then dsS 0 else i

theorem sw_sw (i : Fin S) : sw (sw i) = i := by
  unfold sw
  by_cases h1 : i = dsS 0
  · subst h1; by_cases h0 : (dsS 0).val = 0
    · simp [Fin.ext_iff, h0]
    · simp [Fin.ext_iff, h0]
  · by_cases h0 : i.val = 0
    · have : ¬ dsS 0 = ⟨0, hS⟩ := by intro h; apply h1; apply Fin.ext; rw [h0, h]
      simp [h1, h0, Fin.ext_iff] at *

    · simp [h1, h0]

/-- `k ∈ 1..6` for the chain placeholder `RS (chS k)`, else `0`. -/
def phk (i : Fin S) : Nat :=
  if i = RS (chS 1) then 1 else if i = RS (chS 2) then 2 else if i = RS (chS 3) then 3 else
  if i = RS (chS 4) then 4 else if i = RS (chS 5) then 5 else if i = RS (chS 6) then 6 else 0

theorem phk_ch : ∀ k, 1 ≤ k → k ≤ 6 → phk (RS (chS k)) = k := by
  intro k h1 h6
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

theorem phk_pos (i : Fin S) (h : phk i ≠ 0) : ∃ k, 1 ≤ k ∧ k ≤ 6 ∧ i = RS (chS k) := by
  unfold phk at h
  split at h; · exact ⟨1, by omega, by omega, by assumption⟩
  split at h; · exact ⟨2, by omega, by omega, by assumption⟩
  split at h; · exact ⟨3, by omega, by omega, by assumption⟩
  split at h; · exact ⟨4, by omega, by omega, by assumption⟩
  split at h; · exact ⟨5, by omega, by omega, by assumption⟩
  split at h; · exact ⟨6, by omega, by omega, by assumption⟩
  exact absurd rfl h

section
variable (vv : Nat → Nat)

def V : Nat := vv 1 + vv 2 + vv 3 + vv 4 + vv 5 + vv 6
def Q : Nat := S + 7 * (V vv + 1)
theorem hQ : 0 < Q vv := by unfold Q; have := hS; omega

def chIdx (k j : Nat) : Fin (Q vv) :=
  if h : S + k * (V vv + 1) + j < Q vv then ⟨_, h⟩ else ⟨0, hQ vv⟩

def f (i : Fin S) : Fin (Q vv) :=
  if phk i = 0 then ⟨(sw i).val, by unfold Q; have := (sw i).isLt; omega⟩ else chIdx vv (phk i) 0

def chδ (j : Fin (Q vv)) (x : Cell) : Option (Fin (Q vv) × Cell × Dir) :=
  let t := j.val - S
  let k := t / (V vv + 1)
  let i := t % (V vv + 1)
  if 1 ≤ k ∧ k ≤ 6 then
    if i < vv k then
      match x with
      | .work a => if a = 1 then some (chIdx vv k (i + 1), .work 1, .R) else some (f vv (RS rO0), .work 0, .L)
      | _ => none
    else if i = vv k then
      match x with
      | .work a => some (f vv (RS rO1), .work a, .L)
      | _ => none
    else none
  else none

def FM : Machine (Q vv) :=
  ⟨fun j x => if h : j.val < S then
      (if phk (sw ⟨j.val, h⟩) = 0 then (CM.δ (sw ⟨j.val, h⟩) x).map (fun y => (f vv y.1, y.2.1, y.2.2)) else none)
    else chδ vv j x⟩

theorem hom : Hom CM (FM vv) (f vv) (fun i => phk i = 0) := by
  intro i hi x
  have hlt : (f vv i).val < S := by simp [f, hi]
  have hsw : sw ⟨(f vv i).val, hlt⟩ = i := by
    have : (⟨(f vv i).val, hlt⟩ : Fin S) = sw i := by apply Fin.ext; simp [f, hi]
    rw [this, sw_sw]
  simp only [FM, dif_pos hlt, hsw, hi, if_true]

theorem bad (i : Fin S) (hi : ¬ phk i = 0) (x : Cell) : CM.δ i x = none := by
  obtain ⟨k, h1, h6, rfl⟩ := phk_pos i hi
  exact chS_none k h1 h6 x

theorem vv_le (k : Nat) (h1 : 1 ≤ k) (h6 : k ≤ 6) : vv k ≤ V vv := by
  unfold V
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem chIdx_val (k j : Nat) (h6 : k ≤ 6) (hj : j ≤ V vv) : (chIdx vv k j).val = S + k * (V vv + 1) + j := by
  have : S + k * (V vv + 1) + j < Q vv := by
    unfold Q
    have : k * (V vv + 1) ≤ 6 * (V vv + 1) := Nat.mul_le_mul_right _ h6
    omega
  simp [chIdx, this]

theorem chδ_at (k j : Nat) (h1 : 1 ≤ k) (h6 : k ≤ 6) (hj : j ≤ V vv) (x : Cell) :
    (FM vv).δ (chIdx vv k j) x =
      if j < vv k then
        (match x with
        | .work a => if a = 1 then some (chIdx vv k (j + 1), .work 1, .R) else some (f vv (RS rO0), .work 0, .L)
        | _ => none)
      else if j = vv k then
        (match x with
        | .work a => some (f vv (RS rO1), .work a, .L)
        | _ => none)
      else none := by
  have hv := chIdx_val vv k j h6 hj
  have hn : ¬ (chIdx vv k j).val < S := by omega
  have ht : (chIdx vv k j).val - S = j + (V vv + 1) * k := by rw [hv, Nat.mul_comm]; omega
  have hk : ((chIdx vv k j).val - S) / (V vv + 1) = k := by
    rw [ht, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; omega
  have hi : ((chIdx vv k j).val - S) % (V vv + 1) = j := by
    rw [ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  show (if h : (chIdx vv k j).val < S then _ else chδ vv (chIdx vv k j) x) = _
  rw [dif_neg hn]
  unfold chδ
  simp only []
  rw [hk, hi, if_pos ⟨h1, h6⟩]

theorem chain_spec (k : Nat) (h1 : 1 ≤ k) (h6 : k ≤ 6) :
    ChainSpec (FM vv) (chIdx vv k) (vv k) (f vv (RS rO0)) (f vv (RS rO1)) := by
  have hle := vv_le vv k h1 h6
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun a => ?_⟩
  · rw [chδ_at vv k j h1 h6 (by omega)]; simp [hj]
  · rw [chδ_at vv k j h1 h6 (by omega)]; simp [hj]
  · rw [chδ_at vv k (vv k) h1 h6 hle]; simp

theorem f_good (r : Fin m) (h : phk (RS r) = 0) : f vv (RS r) = ⟨(sw (RS r)).val, by unfold Q; have := (sw (RS r)).isLt; omega⟩ := by
  simp [f, h]

theorem f_ds : f vv (dsS 0) = ⟨0, hQ vv⟩ := by
  have h0 : phk (dsS 0) = 0 := by decide
  apply Fin.ext; simp [f, h0, sw]

theorem good_rZ : phk (RS rZ) = 0 := by decide
theorem good_rO0 : phk (RS rO0) = 0 := by decide
theorem good_rO1 : phk (RS rO1) = 0 := by decide
theorem f_ch (k : Nat) (h1 : 1 ≤ k) (h6 : k ≤ 6) : f vv (RS (chS k)) = chIdx vv k 0 := by
  have := phk_ch k h1 h6
  simp [f, this]; omega

end

theorem hw_of_isBB {n v : Nat} (hv : IsBB n v) (R : Nat) : HaltsWithin n R ↔ v ≤ R := by
  obtain ⟨h, ⟨M, hM⟩, hmax⟩ := hv
  exact ⟨fun hw => hw h M v hM, fun hle h' M t ht => Nat.le_trans (hmax M t ht) hle⟩

/-- The answer step: from a reachable halting configuration on `rZ` with the right first cell. -/
theorem answer {q : Nat} {M : Machine q} {c : Config q} {s : Fin q} (a : Fin 2) (T' : List (Fin 2)) (P : Prop)
    (r : Reach M c ⟨s, 0, a :: T'⟩) (hs : step M ⟨s, 0, a :: T'⟩ = none) (hiff : a = 1 ↔ P) :
    (P → HaltsWithWork0 M c 1) ∧ (¬ P → HaltsWithWork0 M c 0) := by
  refine ⟨fun hP => ?_, fun hP => ?_⟩
  · have := hiff.2 hP; subst this; exact work0_of_reach r hs rfl
  · have ha : a = 0 := by
      rcases (show a = 0 ∨ a = 1 by omega) with h | h
      · exact h
      · exact absurd (hiff.1 h) hP
    subst ha; exact work0_of_reach r hs rfl

/-- **DP-038** from `HaltBound`, the BB values for n ≤ 6 and a lower bound for n ≥ 7. -/
theorem dp038_of (hHB : Targets.HaltBound) (vv : Nat → Nat) (hvv : ∀ k, 1 ≤ k → k ≤ 6 → IsBB k (vv k))
    (hLB : ∀ n, 7 ≤ n → ∀ R, R < 2 ^ (n + 4) + 2 * n + 11 → ¬ HaltsWithin n R) :
    Targets.HaltsWithinWork0DeciderUnary := by
  refine ⟨Q vv, hQ vv, FM vv, fun n R hn => ?_⟩
  have hstart : pairUnaryInput (Q vv) (hQ vv) n R = fC (f vv) ⟨dsS 0, 1, Iin n R⟩ := by
    simp only [pairUnaryInput, fC, f_ds, Iin]; simp
  rw [hstart]
  have xf := fun {a b : Config S} (h : Reach CM a b) => Reach.hom (hom vv) (bad) h
  rcases Nat.lt_or_ge n 7 with hsm | hbig
  · have r1 := xf (cm_small n R hn (by omega))
    simp only [fC, f_ch vv n hn (by omega)] at r1
    have hc := chain (FM vv) (chIdx vv n) (vv n) _ _ (chain_spec vv n hn (by omega)) (List.replicate n (1 : Fin 2) ++ [(0 : Fin 2)]) [0] R
    have eI : Iin n R = (List.replicate n (1 : Fin 2) ++ [(0 : Fin 2)]) ++ List.replicate R (1 : Fin 2) ++ 0 :: [0] := by simp [Iin]
    have hw := hw_of_isBB (hvv n hn (by omega)) R
    rcases Nat.lt_or_ge R (vv n) with hlt | hge
    · have r2 := hc.2 hlt
      obtain ⟨T', r3, hs⟩ := out0 ((List.replicate n (1 : Fin 2) ++ [(0 : Fin 2)]) ++ List.replicate R (1 : Fin 2)) [0, 0] (by simp)
      have r3' := xf r3
      have hs' := halt_hom (hom vv) _ good_rZ hs
      simp only [fC] at r3' hs'
      refine answer 0 T' _ ?_ hs' ⟨fun h => absurd h (by decide), fun h => absurd (hw.1 h) (by omega)⟩
      rw [eI] at r1
      have r2' : Reach (FM vv) ⟨chIdx vv n 0, n + 2, (List.replicate n (1 : Fin 2) ++ [(0 : Fin 2)]) ++ List.replicate R (1 : Fin 2) ++ 0 :: [0]⟩
          ⟨f vv (RS rO0), ((List.replicate n (1 : Fin 2) ++ [(0 : Fin 2)]) ++ List.replicate R (1 : Fin 2)).length,
            ((List.replicate n (1 : Fin 2) ++ [(0 : Fin 2)]) ++ List.replicate R (1 : Fin 2)) ++ [0, 0]⟩ :=
        Reach.cast r2 (by simp) rfl (by simp; omega) (by simp)
      have := r1.trans (r2'.trans r3'); rw [← eI] at this; exact this
    · have r2 := hc.1 hge
      obtain ⟨T', r3, hs⟩ := out1 ((List.replicate n (1 : Fin 2) ++ [(0 : Fin 2)]) ++ List.replicate (vv n) (1 : Fin 2)) (by simp)
        (List.replicate (R - vv n) (1 : Fin 2) ++ [0, 0])
      have r3' := xf r3
      have hs' := halt_hom (hom vv) _ good_rZ hs
      simp only [fC] at r3' hs'
      refine answer 1 T' _ ?_ hs' ⟨fun _ => hw.2 hge, fun _ => rfl⟩
      rw [eI] at r1
      have eT : (List.replicate n (1 : Fin 2) ++ [(0 : Fin 2)]) ++ List.replicate R (1 : Fin 2) ++ 0 :: [0] =
          ((List.replicate n (1 : Fin 2) ++ [(0 : Fin 2)]) ++ List.replicate (vv n) (1 : Fin 2)) ++ (List.replicate (R - vv n) (1 : Fin 2) ++ [0, 0]) := by
        obtain ⟨d, hd⟩ : ∃ d, R = vv n + d := ⟨R - vv n, by omega⟩
        have e2 : List.replicate (vv n) (1 : Fin 2) ++ (List.replicate d 1 ++ [0, 0]) =
            List.replicate (vv n + d) 1 ++ [0, 0] := by
          rw [← List.append_assoc, List.replicate_append_replicate]
        rw [hd, show vv n + d - vv n = d by omega]; simp [e2]
      rw [eT] at r1 r2
      have r2' : Reach (FM vv) ⟨chIdx vv n 0, n + 2,
            ((List.replicate n (1 : Fin 2) ++ [(0 : Fin 2)]) ++ List.replicate (vv n) (1 : Fin 2)) ++ (List.replicate (R - vv n) (1 : Fin 2) ++ [0, 0])⟩
          ⟨f vv (RS rO1), ((List.replicate n (1 : Fin 2) ++ [(0 : Fin 2)]) ++ List.replicate (vv n) (1 : Fin 2)).length,
            ((List.replicate n (1 : Fin 2) ++ [(0 : Fin 2)]) ++ List.replicate (vv n) (1 : Fin 2)) ++ (List.replicate (R - vv n) (1 : Fin 2) ++ [0, 0])⟩ :=
        Reach.cast r2 (by simp) rfl (by simp; omega) rfl
      have := r1.trans (r2'.trans r3'); rw [← eT, ← eI] at this; exact this
  · obtain ⟨a, T', r, hs, hiff⟩ := cm_big hHB hLB n R hbig
    have r' := xf r
    have hs' := halt_hom (hom vv) _ good_rZ hs
    simp only [fC] at r' hs'
    exact answer a T' _ r' hs' hiff

end DLBAParity.HwDec6.Final
