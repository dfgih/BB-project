import DLBAParity.Lemmas
import DLBAProofs.SweepLadder

/-!
# The even sweep-ladder machine in the DLBA parity model

Port of `dlba_work/lean/DLBASweepLadderEven.lean` (no-stay model) to `DLBAParity`:
`evenLadder k` has `2k+2` states; states `0..2k` alternate right/left sweeps and hand
over to the next state at the endmarkers, state `0` bounces off the left endmarker, and
state `2k+1` is the increment state entered at the right end with its carry running to
the left. On a blank tape of length `L ≥ 1` the machine runs exactly
`((2k)·L + (2k+6))·2^L − 5` steps and halts.
-/

namespace DLBAParity.Solved

open DLBAParity

/-! ## The machine -/

/-- The even sweep-ladder machine: `2*k+2` states. -/
def evenLadder (k : Nat) : Machine (2*k+2) where
  δ := fun q cell =>
    if hq : q.val = 2*k+1 then
      match cell with
      | .work a =>
          if ha : a.val = 1 then
            some (q, .work ⟨0, by decide⟩, .L)
          else
            some (⟨0, by omega⟩, .work ⟨1, by decide⟩, .L)
      | _ => none
    else
      if hp : q.val % 2 = 0 then
        match cell with
        | .work a => some (q, .work a, .R)
        | .rend => some (⟨q.val + 1, by omega⟩, .rend, .L)
        | .lend => if h0 : q.val = 0 then some (q, .lend, .R) else none
      else
        match cell with
        | .work a => some (q, .work a, .L)
        | .lend => some (⟨q.val + 1, by omega⟩, .lend, .R)
        | .rend => none

private theorem δ_even_work (k i : Nat) (hi : i < 2*k+1) (hev : i % 2 = 0) (a : Fin 2) :
    (evenLadder k).δ (⟨i, by omega⟩ : Fin (2*k+2)) (.work a) =
      some (⟨i, by omega⟩, .work a, .R) := by
  show (evenLadder k).δ _ _ = _
  unfold evenLadder
  have h1 : ¬ (i = 2*k+1) := by omega
  simp only [h1, dif_neg, not_false_eq_true, hev, dif_pos]

private theorem δ_even_rend (k i : Nat) (hi : i < 2*k+1) (hev : i % 2 = 0) :
    (evenLadder k).δ (⟨i, by omega⟩ : Fin (2*k+2)) .rend =
      some (⟨i+1, by omega⟩, .rend, .L) := by
  show (evenLadder k).δ _ _ = _
  unfold evenLadder
  have h1 : ¬ (i = 2*k+1) := by omega
  simp only [h1, dif_neg, not_false_eq_true, hev, dif_pos]

private theorem δ_odd_work (k i : Nat) (hi : i < 2*k+1) (hodd : i % 2 = 1) (a : Fin 2) :
    (evenLadder k).δ (⟨i, by omega⟩ : Fin (2*k+2)) (.work a) =
      some (⟨i, by omega⟩, .work a, .L) := by
  show (evenLadder k).δ _ _ = _
  unfold evenLadder
  have h1 : ¬ (i = 2*k+1) := by omega
  simp only [h1, dif_neg, not_false_eq_true, hodd]
  rfl

private theorem δ_odd_lend (k i : Nat) (hi : i < 2*k+1) (hodd : i % 2 = 1) :
    (evenLadder k).δ (⟨i, by omega⟩ : Fin (2*k+2)) .lend =
      some (⟨i+1, by omega⟩, .lend, .R) := by
  show (evenLadder k).δ _ _ = _
  unfold evenLadder
  have h1 : ¬ (i = 2*k+1) := by omega
  simp only [h1, dif_neg, not_false_eq_true, hodd]
  rfl

private theorem δ_zero_lend (k : Nat) :
    (evenLadder k).δ (⟨0, by omega⟩ : Fin (2*k+2)) .lend =
      some (⟨0, by omega⟩, .lend, .R) := by
  unfold evenLadder
  have h1 : ¬ ((⟨0, by omega⟩ : Fin (2*k+2)).val = 2*k+1) := by
    show ¬ ((0 : Nat) = 2*k+1); omega
  have h2 : (⟨0, by omega⟩ : Fin (2*k+2)).val % 2 = 0 := by
    show (0 : Nat) % 2 = 0; decide
  simp only [h1, dif_neg, not_false_eq_true, h2, dif_pos]

private theorem δ_inc_one (k : Nat) (a : Fin 2) (ha : a.val = 1) :
    (evenLadder k).δ (⟨2*k+1, by omega⟩ : Fin (2*k+2)) (.work a) =
      some (⟨2*k+1, by omega⟩, .work ⟨0, by decide⟩, .L) := by
  show (evenLadder k).δ _ _ = _
  unfold evenLadder
  simp [ha]

private theorem δ_inc_zero (k : Nat) (a : Fin 2) (ha : a.val = 0) :
    (evenLadder k).δ (⟨2*k+1, by omega⟩ : Fin (2*k+2)) (.work a) =
      some (⟨0, by omega⟩, .work ⟨1, by decide⟩, .L) := by
  show (evenLadder k).δ _ _ = _
  unfold evenLadder
  have h1 : ¬ (a.val = 1) := by omega
  simp [h1]

private theorem δ_inc_lend (k : Nat) :
    (evenLadder k).δ (⟨2*k+1, by omega⟩ : Fin (2*k+2)) .lend = none := by
  show (evenLadder k).δ _ _ = _
  unfold evenLadder
  simp

private theorem δ_inc_rend (k : Nat) :
    (evenLadder k).δ (⟨2*k+1, by omega⟩ : Fin (2*k+2)) .rend = none := by
  show (evenLadder k).δ _ _ = _
  unfold evenLadder
  simp

/-! ## One-step lemmas for the sweep states -/

private theorem step_even_work (k L i h : Nat) (hi : i < 2*k+1) (hev : i % 2 = 0)
    (hh1 : 1 ≤ h) (hh2 : h ≤ L) (f : Fin L → Fin 2) :
    step (evenLadder k) (⟨⟨i, by omega⟩, h, toList f⟩ : Config (2*k+2)) =
      some ⟨⟨i, by omega⟩, h + 1, toList f⟩ := by
  have hread : read (⟨⟨i, by omega⟩, h, toList f⟩ : Config (2*k+2)) = .work (f ⟨h - 1, by omega⟩) := by
    have := read_toList_work (q := 2*k+2) (⟨i, by omega⟩ : Fin (2*k+2)) (h - 1) (by omega) f
    rwa [show h - 1 + 1 = h by omega] at this
  rw [step_work_right (evenLadder k) (⟨i, by omega⟩) h (toList f) _ (⟨i, by omega⟩) _
    hread (δ_even_work k i hi hev _) (by rw [toList_length]; exact hh2)]
  rw [show (toList f).set (h - 1) (f ⟨h - 1, by omega⟩) = toList f from toList_set_self f ⟨h - 1, by omega⟩]

private theorem step_odd_work (k L i h : Nat) (hi : i < 2*k+1) (hodd : i % 2 = 1)
    (hh1 : 1 ≤ h) (hh2 : h ≤ L) (f : Fin L → Fin 2) :
    step (evenLadder k) (⟨⟨i, by omega⟩, h, toList f⟩ : Config (2*k+2)) =
      some ⟨⟨i, by omega⟩, h - 1, toList f⟩ := by
  have hread : read (⟨⟨i, by omega⟩, h, toList f⟩ : Config (2*k+2)) = .work (f ⟨h - 1, by omega⟩) := by
    have := read_toList_work (q := 2*k+2) (⟨i, by omega⟩ : Fin (2*k+2)) (h - 1) (by omega) f
    rwa [show h - 1 + 1 = h by omega] at this
  rw [step_work_left (evenLadder k) (⟨i, by omega⟩) h (toList f) _ (⟨i, by omega⟩) _
    hread (δ_odd_work k i hi hodd _) hh1]
  rw [show (toList f).set (h - 1) (f ⟨h - 1, by omega⟩) = toList f from toList_set_self f ⟨h - 1, by omega⟩]

private theorem step_even_rend (k L i : Nat) (hi : i < 2*k+1) (hev : i % 2 = 0)
    (f : Fin L → Fin 2) :
    step (evenLadder k) (⟨⟨i, by omega⟩, L + 1, toList f⟩ : Config (2*k+2)) =
      some ⟨⟨i + 1, by omega⟩, L, toList f⟩ := by
  have hstep := step_rend_left (evenLadder k) (⟨i, by omega⟩) (L + 1) (toList f)
    (⟨i + 1, by omega⟩) (read_toList_rend (q := 2*k+2) (⟨i, by omega⟩ : Fin (2*k+2)) f)
    (δ_even_rend k i hi hev)
  rw [show L + 1 - 1 = L by omega] at hstep
  exact hstep

private theorem step_odd_lend (k L i : Nat) (hi : i < 2*k+1) (hodd : i % 2 = 1)
    (f : Fin L → Fin 2) :
    step (evenLadder k) (⟨⟨i, by omega⟩, 0, toList f⟩ : Config (2*k+2)) =
      some ⟨⟨i + 1, by omega⟩, 1, toList f⟩ := by
  have hstep := step_lend_right (evenLadder k) (⟨i, by omega⟩) 0 (toList f)
    (⟨i + 1, by omega⟩) (read_toList_lend (q := 2*k+2) (⟨i, by omega⟩ : Fin (2*k+2)) f)
    (δ_odd_lend k i hi hodd)
  rw [show (0 : Nat) + 1 = 1 from rfl] at hstep
  exact hstep

private theorem step_zero_lend (k L : Nat) (f : Fin L → Fin 2) :
    step (evenLadder k) (⟨⟨0, by omega⟩, 0, toList f⟩ : Config (2*k+2)) =
      some ⟨⟨0, by omega⟩, 1, toList f⟩ := by
  have hstep := step_lend_right (evenLadder k) (⟨0, by omega⟩) 0 (toList f)
    (⟨0, by omega⟩) (read_toList_lend (q := 2*k+2) (⟨0, by omega⟩ : Fin (2*k+2)) f)
    (δ_zero_lend k)
  rw [show (0 : Nat) + 1 = 1 from rfl] at hstep
  exact hstep


/-! ## The sweep lemmas -/

/-- Right sweep: an even sweep state `i < 2k+1` starting at head `h ≥ 1` with `h + d = L+1`
reaches state `i+1` at head `L` in `d+1` steps. -/
private theorem right_sweep_pos (k L i d h : Nat) (hi : i < 2*k+1) (hev : i % 2 = 0)
    (hh1 : 1 ≤ h) (hd : h + d = L + 1) (f : Fin L → Fin 2) :
    run (evenLadder k) (d + 1) (⟨⟨i, by omega⟩, h, toList f⟩ : Config (2*k+2)) =
      some ⟨⟨i + 1, by omega⟩, L, toList f⟩ := by
  induction d generalizing h with
  | zero =>
    have hh : h = L + 1 := by omega
    subst hh
    rw [run_one_eq]
    exact step_even_rend k L i hi hev f
  | succ d ih =>
    have hle : h ≤ L := by omega
    rw [show d + 1 + 1 = 1 + (d + 1) by omega]
    rw [run_add, run_one_eq, step_even_work k L i h hi hev hh1 hle f]
    simp only [Option.bind_some]
    exact ih (h + 1) (by omega) (by omega)

/-- Left sweep: an odd sweep state `i < 2k+1` at head `h ≤ L` reaches state `i+1` at head 1
in `h+1` steps. -/
private theorem left_sweep (k L i h : Nat) (hi : i < 2*k+1) (hodd : i % 2 = 1) (hh : h ≤ L)
    (f : Fin L → Fin 2) :
    run (evenLadder k) (h + 1) (⟨⟨i, by omega⟩, h, toList f⟩ : Config (2*k+2)) =
      some ⟨⟨i + 1, by omega⟩, 1, toList f⟩ := by
  induction h with
  | zero =>
    rw [run_one_eq]
    exact step_odd_lend k L i hi hodd f
  | succ h ih =>
    have hle : h ≤ L := by omega
    rw [show h + 1 + 1 = 1 + (h + 1) by omega]
    rw [run_add, run_one_eq, step_odd_work k L i (h + 1) hi hodd (by omega) (by omega) f]
    simp only [Option.bind_some]
    exact ih hle

/-- The bounce: state `0` at head `0` reaches state `1` at head `L` in `L+2` steps. -/
private theorem bounce (k L : Nat) (f : Fin L → Fin 2) :
    run (evenLadder k) (L + 2) (⟨⟨0, by omega⟩, 0, toList f⟩ : Config (2*k+2)) =
      some ⟨⟨1, by omega⟩, L, toList f⟩ := by
  have h1 : run (evenLadder k) 1 (⟨⟨0, by omega⟩, 0, toList f⟩ : Config (2*k+2)) =
      some ⟨⟨0, by omega⟩, 1, toList f⟩ := by
    rw [run_one_eq]; exact step_zero_lend k L f
  have h2 := right_sweep_pos k L 0 L 1 (by omega) (by decide) (by omega) (by omega) f
  have h := run_trans (evenLadder k) h1 h2
  rw [show 1 + (L + 1) = L + 2 by omega] at h
  exact h

/-- Right sweep with bounce: an even sweep state `i` at head `h` with `h + d = L+1` and
`1 ≤ h ∨ i = 0` reaches state `i+1` at head `L` in `d+1` steps. -/
private theorem right_sweep_even (k L i d h : Nat) (hi : i < 2*k+1) (hev : i % 2 = 0)
    (hd : h + d = L + 1) (hcase : 1 ≤ h ∨ i = 0) (f : Fin L → Fin 2) :
    run (evenLadder k) (d + 1) (⟨⟨i, by omega⟩, h, toList f⟩ : Config (2*k+2)) =
      some ⟨⟨i + 1, by omega⟩, L, toList f⟩ := by
  by_cases h1 : 1 ≤ h
  · exact right_sweep_pos k L i d h hi hev h1 hd f
  · have hh : h = 0 := by omega
    have hi0 : i = 0 := by rcases hcase with hc | hc <;> omega
    have hd' : d + 1 = L + 2 := by omega
    rw [hd']
    have hb := bounce k L f
    have hstart : (⟨⟨i, by omega⟩, h, toList f⟩ : Config (2*k+2)) =
        (⟨⟨0, by omega⟩, 0, toList f⟩ : Config (2*k+2)) := by
      apply cfg_eq
      · exact Fin.ext hi0
      · exact hh
      · rfl
    have hend : (⟨⟨0 + 1, by omega⟩, L, toList f⟩ : Config (2*k+2)) =
        (⟨⟨i + 1, by omega⟩, L, toList f⟩ : Config (2*k+2)) := by
      have hval : (0 : Nat) + 1 = i + 1 := by omega
      apply cfg_eq
      · exact Fin.ext hval
      · rfl
      · rfl
    rw [hstart, hb]
    exact congrArg some hend

/-- A left sweep followed by a right sweep: `(2j+1, L)` reaches `(2j+3, L)` in `2(L+1)` steps. -/
private theorem pair_step_e (k L j : Nat) (hj : j + 1 ≤ k) (f : Fin L → Fin 2) :
    run (evenLadder k) (2*(L + 1))
        (⟨⟨2*j+1, by omega⟩, L, toList f⟩ : Config (2*k+2)) =
      some ⟨⟨2*j+3, by omega⟩, L, toList f⟩ := by
  have hl := left_sweep k L (2*j+1) L (by omega) (by omega) (by omega) f
  have hr := right_sweep_pos k L (2*j+2) L 1 (by omega) (by omega) (by omega) (by omega) f
  have hl' : run (evenLadder k) (L + 1)
      (⟨⟨2*j+1, by omega⟩, L, toList f⟩ : Config (2*k+2)) =
      some ⟨⟨2*j+2, by omega⟩, 1, toList f⟩ := hl
  have h := run_trans (evenLadder k) hl' hr
  rw [show L + 1 + (L + 1) = 2*(L + 1) by omega] at h
  exact h

/-- The sweep chain: `m` sweep pairs from `(2j+1, L)` cost `2m(L+1)` steps. -/
private theorem chain_e (k L j m : Nat) (hj : j + m ≤ k) (f : Fin L → Fin 2) :
    run (evenLadder k) (2*m*(L + 1))
        (⟨⟨2*j+1, by omega⟩, L, toList f⟩ : Config (2*k+2)) =
      some ⟨⟨2*(j + m)+1, by omega⟩, L, toList f⟩ := by
  induction m generalizing j with
  | zero =>
    have h0 : 2*0*(L + 1) = 0 := by omega
    have hval : 2*j+1 = 2*(j + 0)+1 := by omega
    rw [h0]
    exact congrArg some (cfg_eq (Fin.ext hval) rfl rfl)
  | succ m ih =>
    have hpair := pair_step_e k L j (by omega) f
    have hih := ih (j + 1) (by omega)
    have h := run_trans (evenLadder k) hpair hih
    have he : 2*(L + 1) + 2*m*(L + 1) = 2*(m + 1)*(L + 1) := by
      rw [← Nat.add_mul, show 2 + 2*m = 2*(m + 1) by omega]
    rw [he] at h
    have hval : 2*(j + (m + 1))+1 = 2*((j + 1) + m)+1 := by omega
    have hc : (⟨⟨2*(j + (m + 1))+1, by omega⟩, L, toList f⟩ : Config (2*k+2)) =
        ⟨⟨2*((j + 1) + m)+1, by omega⟩, L, toList f⟩ :=
      cfg_eq (Fin.ext hval) rfl rfl
    rw [hc]
    exact h

/-- The initial sweep block: `(0, 1, t)` reaches the increment state `2k+1` at head `L` in
`(2k+1)(L+1)` steps. -/
private theorem to_increment (k L : Nat) (f : Fin L → Fin 2) :
    run (evenLadder k) ((2*k+1)*(L + 1))
        (⟨⟨0, by omega⟩, 1, toList f⟩ : Config (2*k+2)) =
      some ⟨⟨2*k+1, by omega⟩, L, toList f⟩ := by
  have h1 := right_sweep_even k L 0 L 1 (by omega) (by decide) (by omega) (Or.inr rfl) f
  have h2 := chain_e k L 0 k (by omega) f
  have h := run_trans (evenLadder k) h1 h2
  have hk1 : 2*k*(L+1) = 2*k*L + 2*k := by rw [Nat.mul_add (2*k) L 1, Nat.mul_one]
  have hlen : L + 1 + 2*k*(L + 1) = (2*k+1)*(L + 1) := by
    rw [hk1, Nat.add_mul, Nat.one_mul, hk1]
    omega
  rw [hlen] at h
  have hval : 2*(0+k)+1 = 2*k+1 := by omega
  have hc : (⟨⟨2*(0+k)+1, by omega⟩, L, toList f⟩ : Config (2*k+2)) =
      ⟨⟨2*k+1, by omega⟩, L, toList f⟩ := cfg_eq (Fin.ext hval) rfl rfl
  rw [← hc]
  exact h


/-! ## The counter encodings -/

/-- The right-to-left tape encoding: cell index `i` (0-based) holds bit `L-1-i` of `v`, so
cell `L` (head `L`) carries the least significant bit. -/
private def encR (L v : Nat) : Fin L → Fin 2 := fun i => bitOf v (L - 1 - i.val)

/-- A partially cleared encoding: cell `i ≤ p` holds bit `p-i` of `u`, and the cells to the
right of `p` are zero. `tapeLeft L (L-1) u` is `encR L u`. -/
private def tapeLeft (L p u : Nat) : Fin L → Fin 2 :=
  fun i => if p < i.val then ⟨0, by decide⟩ else bitOf u (p - i.val)

private theorem tapeLeft_apply_gt {L p u : Nat} (i : Fin L) (h : p < i.val) :
    tapeLeft L p u i = ⟨0, by decide⟩ := by
  show (if p < i.val then (⟨0, by decide⟩ : Fin 2) else bitOf u (p - i.val)) = ⟨0, by decide⟩
  rw [if_pos h]

private theorem tapeLeft_apply_le {L p u : Nat} (i : Fin L) (h : i.val ≤ p) :
    tapeLeft L p u i = bitOf u (p - i.val) := by
  show (if p < i.val then (⟨0, by decide⟩ : Fin 2) else bitOf u (p - i.val)) = bitOf u (p - i.val)
  rw [if_neg (by omega)]

private theorem tapeLeft_cell {L p u : Nat} (hp : p < L) :
    tapeLeft L p u ⟨p, hp⟩ = bitOf u 0 := by
  rw [tapeLeft_apply_le _ (by show p ≤ p; omega)]
  show bitOf u (p - p) = bitOf u 0
  rw [show p - p = 0 by omega]

private theorem tapeLeft_top (L u : Nat) : tapeLeft L (L - 1) u = encR L u := by
  funext i
  rw [tapeLeft_apply_le i (by omega)]
  rfl

private theorem encR_zero (L : Nat) : encR L 0 = fun _ => ⟨0, by decide⟩ := by
  funext i
  show bitOf 0 (L - 1 - i.val) = ⟨0, by decide⟩
  apply Fin.ext
  show ((0 : Nat) / 2^(L - 1 - i.val)) % 2 = 0
  simp

private theorem encR_all_ones (L : Nat) : encR L (2^L - 1) = fun _ => ⟨1, by decide⟩ := by
  funext i
  show bitOf (2^L - 1) (L - 1 - i.val) = ⟨1, by decide⟩
  apply Fin.ext
  show ((2^L - 1) / 2^(L - 1 - i.val)) % 2 = 1
  have hdiv := div_two_pow_sub_one L (L - 1 - i.val) (by omega)
  rw [show L - (L - 1 - i.val) = i.val + 1 by omega] at hdiv
  rw [hdiv]
  have h2 : (2 : Nat)^(i.val + 1) = 2^i.val * 2 := Nat.pow_succ 2 i.val
  have hpos : 1 ≤ 2^i.val := Nat.two_pow_pos i.val
  omega

/-- Even `u`: flipping the read cell from `0` to `1`. -/
private theorem tapeLeft_update_even (L p u : Nat) (hp : p < L) (hu : u % 2 = 0) :
    upd (tapeLeft L p u) ⟨p, hp⟩ ⟨1, by decide⟩ = tapeLeft L p (u + 1) := by
  funext i
  rw [upd]
  by_cases hlt : i.val < p
  · have hne : i ≠ ⟨p, hp⟩ := by
      intro h
      have hv : i.val = p := by rw [h]
      omega
    rw [if_neg hne, tapeLeft_apply_le i (by omega), tapeLeft_apply_le i (by omega)]
    exact (bitOf_add_one_even u (p - i.val) hu (by omega)).symm
  · by_cases heq : i.val = p
    · have hi : i = ⟨p, hp⟩ := Fin.ext heq
      rw [if_pos hi, tapeLeft_apply_le i (by omega)]
      show (⟨1, by decide⟩ : Fin 2) = bitOf (u + 1) (p - i.val)
      rw [show p - i.val = 0 by omega, bitOf_zero]
      apply Fin.ext
      show 1 = (u + 1) % 2
      omega
    · have hne : i ≠ ⟨p, hp⟩ := by intro h; rw [h] at heq; exact heq rfl
      rw [if_neg hne, tapeLeft_apply_gt i (by omega), tapeLeft_apply_gt i (by omega)]

/-- Odd `u`: the carry writes `0` and clears the cell, moving the clearing frontier one cell
to the left. -/
private theorem tapeLeft_update_odd (L p u : Nat) (hp : p < L) (hp1 : 1 ≤ p) (_hu : u % 2 = 1) :
    upd (tapeLeft L p u) ⟨p, hp⟩ ⟨0, by decide⟩ = tapeLeft L (p - 1) (u / 2) := by
  funext i
  rw [upd]
  by_cases hlt : i.val < p
  · have hne : i ≠ ⟨p, hp⟩ := by
      intro h
      have hv : i.val = p := by rw [h]
      omega
    rw [if_neg hne, tapeLeft_apply_le i (by omega), tapeLeft_apply_le i (by omega)]
    calc bitOf u (p - i.val) = bitOf u ((p - 1 - i.val) + 1) := by congr 1; omega
      _ = bitOf (u / 2) (p - 1 - i.val) := bitOf_succ u (p - 1 - i.val)
  · by_cases heq : i.val = p
    · have hi : i = ⟨p, hp⟩ := Fin.ext heq
      rw [if_pos hi, tapeLeft_apply_gt i (by omega)]
    · have hne : i ≠ ⟨p, hp⟩ := by intro h; rw [h] at heq; exact heq rfl
      rw [if_neg hne, tapeLeft_apply_gt i (by omega), tapeLeft_apply_gt i (by omega)]

/-- Odd `u`: after the carry the mirror of the tape encodes `u + 1`. -/
private theorem tapeLeft_odd_tape (L p u : Nat) (hp1 : 1 ≤ p) (hu : u % 2 = 1) :
    tapeLeft L (p - 1) (u / 2 + 1) = tapeLeft L p (u + 1) := by
  funext i
  by_cases h1 : i.val < p
  · rw [tapeLeft_apply_le i (by omega), tapeLeft_apply_le i (by omega)]
    calc bitOf (u / 2 + 1) (p - 1 - i.val)
        = bitOf (u / 2 + 1) (p - i.val - 1) := by congr 1; omega
      _ = bitOf (u + 1) ((p - i.val - 1) + 1) := (bitOf_add_one_odd u (p - i.val - 1) hu).symm
      _ = bitOf (u + 1) (p - i.val) := by congr 1; omega
  · by_cases h2 : i.val = p
    · rw [tapeLeft_apply_gt i (by omega), tapeLeft_apply_le i (by omega)]
      show (⟨0, by decide⟩ : Fin 2) = bitOf (u + 1) (p - i.val)
      rw [show p - i.val = 0 by omega, bitOf_zero]
      apply Fin.ext
      show 0 = (u + 1) % 2
      omega
    · rw [tapeLeft_apply_gt i (by omega), tapeLeft_apply_gt i (by omega)]

/-! ## The carry phase -/

/-- Carry phase: starting in the increment state `2k+1` at head `p+1` with the tape
`tapeLeft L p u`, where `u` has `t` trailing ones and `t ≤ p < L`, the machine flips those
`t` one-cells to zero moving left, flips the next zero-cell to one and hands over to
state `0` at head `p-t`, in `t+1` steps. -/
private theorem increment_even (k L p u t : Nat) (hpL : p < L) (hpt : t ≤ p)
    (ht : trailingOnes u = t) :
    run (evenLadder k) (t + 1)
      (⟨⟨2*k+1, by omega⟩, p + 1, toList (tapeLeft L p u)⟩ : Config (2*k+2)) =
      some ⟨⟨0, by omega⟩, p - t, toList (tapeLeft L p (u + 1))⟩ := by
  induction t generalizing p u with
  | zero =>
    have hu : u % 2 = 0 := trailingOnes_zero_mod u ht
    have hcell : (tapeLeft L p u ⟨p, hpL⟩).val = 0 := by
      rw [tapeLeft_cell hpL, bitOf_zero_val]
      exact hu
    have hread : read (⟨⟨2*k+1, by omega⟩, p + 1, toList (tapeLeft L p u)⟩ : Config (2*k+2)) =
        .work (tapeLeft L p u ⟨p, hpL⟩) := by
      have := read_toList_work (q := 2*k+2) (⟨2*k+1, by omega⟩ : Fin (2*k+2)) p hpL (tapeLeft L p u)
      rwa [show p + 1 = p + 1 from rfl] at this
    rw [run_one_eq, step_work_left (evenLadder k) (⟨2*k+1, by omega⟩) (p + 1)
      (toList (tapeLeft L p u)) _ (⟨0, by omega⟩) ⟨1, by decide⟩ hread
      (δ_inc_zero k _ hcell) (by omega), Option.some.injEq]
    have hset : (toList (tapeLeft L p u)).set (p + 1 - 1) (⟨1, by decide⟩)
        = toList (tapeLeft L p (u + 1)) := by
      rw [show p + 1 - 1 = p by omega]
      rw [show p = (⟨p, hpL⟩ : Fin L).val from rfl, toList_set]
      rw [show upd (tapeLeft L p u) ⟨p, hpL⟩ ⟨1, by decide⟩ = tapeLeft L p (u + 1) from
        tapeLeft_update_even L p u hpL hu]
    refine cfg_eq rfl (by omega) hset
  | succ t ih =>
    obtain ⟨hu, ht'⟩ := trailingOnes_succ u t ht
    have hp1 : 1 ≤ p := by omega
    have hcell : (tapeLeft L p u ⟨p, hpL⟩).val = 1 := by
      rw [tapeLeft_cell hpL, bitOf_zero_val]
      exact hu
    have hread : read (⟨⟨2*k+1, by omega⟩, p + 1, toList (tapeLeft L p u)⟩ : Config (2*k+2)) =
        .work (tapeLeft L p u ⟨p, hpL⟩) := by
      have := read_toList_work (q := 2*k+2) (⟨2*k+1, by omega⟩ : Fin (2*k+2)) p hpL (tapeLeft L p u)
      rwa [show p + 1 = p + 1 from rfl] at this
    have hfirst : run (evenLadder k) 1
        (⟨⟨2*k+1, by omega⟩, p + 1, toList (tapeLeft L p u)⟩ : Config (2*k+2)) =
        some ⟨⟨2*k+1, by omega⟩, p, toList (tapeLeft L (p - 1) (u / 2))⟩ := by
      rw [run_one_eq, step_work_left (evenLadder k) (⟨2*k+1, by omega⟩) (p + 1)
        (toList (tapeLeft L p u)) _ (⟨2*k+1, by omega⟩) ⟨0, by decide⟩ hread
        (δ_inc_one k _ hcell) (by omega), Option.some.injEq]
      have hset : (toList (tapeLeft L p u)).set (p + 1 - 1) (⟨0, by decide⟩)
          = toList (tapeLeft L (p - 1) (u / 2)) := by
        rw [show p + 1 - 1 = p by omega]
        rw [show p = (⟨p, hpL⟩ : Fin L).val from rfl, toList_set]
        rw [show upd (tapeLeft L p u) ⟨p, hpL⟩ ⟨0, by decide⟩
            = tapeLeft L (p - 1) (u / 2) from tapeLeft_update_odd L p u hpL hp1 hu]
      refine cfg_eq rfl (by omega) hset
    have hih := ih (p - 1) (u / 2) (by omega) (by omega) ht'
    have hih' : run (evenLadder k) (t + 1)
        (⟨⟨2*k+1, by omega⟩, p, toList (tapeLeft L (p - 1) (u / 2))⟩ : Config (2*k+2)) =
        some (⟨⟨0, by omega⟩, p - 1 - t, toList (tapeLeft L (p - 1) (u / 2 + 1))⟩ :
          Config (2*k+2)) := by
      have hstart : (⟨⟨2*k+1, by omega⟩, p, toList (tapeLeft L (p - 1) (u / 2))⟩ :
            Config (2*k+2)) =
          (⟨⟨2*k+1, by omega⟩, p - 1 + 1, toList (tapeLeft L (p - 1) (u / 2))⟩ :
            Config (2*k+2)) := cfg_eq rfl (by omega) rfl
      rw [hstart]
      exact hih
    have hcomb := run_trans (evenLadder k) hfirst hih'
    rw [show 1 + (t + 1) = t + 1 + 1 by omega] at hcomb
    rw [hcomb, Option.some.injEq]
    refine cfg_eq rfl (by omega) ?_
    rw [tapeLeft_odd_tape L p u hp1 hu]

/-! ## The round, iteration and overflow -/

/-- The counter configuration: increment state `2k+1`, head on cell `L`, tape encoding `v`. -/
private def Dcfg (k L v : Nat) : Config (2*k+2) :=
  ⟨⟨2*k+1, by omega⟩, L, toList (encR L v)⟩

/-- The cost of the round that increments `v`: the carry plus the state-`0` sweep plus the
remaining `2k` sweeps. -/
private def roundCost (k L v : Nat) : Nat := 2 * trailingOnes v + (4 + 2*k*(L + 1))

/-- A whole round: `Dcfg k L v` reaches `Dcfg k L (v+1)` in `roundCost k L v` steps, for
`v < 2^L - 1`. -/
private theorem round_step (k L v : Nat) (hk : 1 ≤ k) (hL : 1 ≤ L) (hv : v < 2^L - 1) :
    run (evenLadder k) (roundCost k L v) (Dcfg k L v) = some (Dcfg k L (v + 1)) := by
  obtain ⟨t, ht⟩ : ∃ t, trailingOnes v = t := ⟨_, rfl⟩
  have htL : t < L := by
    have hge := trailingOnes_ge v
    rw [ht] at hge
    by_cases h : t < L
    · exact h
    · exfalso
      have h1 : 2^L ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hinc := increment_even k L (L - 1) v t (by omega) (by omega) ht
  have hinc' : run (evenLadder k) (t + 1) (Dcfg k L v) =
      some (⟨⟨0, by omega⟩, L - 1 - t, toList (encR L (v + 1))⟩ : Config (2*k+2)) := by
    have hstart : Dcfg k L v =
        (⟨⟨2*k+1, by omega⟩, (L - 1) + 1, toList (tapeLeft L (L - 1) v)⟩ : Config (2*k+2)) :=
      cfg_eq rfl (by omega) (by rw [tapeLeft_top])
    rw [hstart, hinc, Option.some.injEq]
    exact cfg_eq rfl (by omega) (by rw [tapeLeft_top])
  have hrs := right_sweep_even k L 0 (t + 2) (L - 1 - t) (by omega) (by decide) (by omega)
    (Or.inr rfl) (encR L (v + 1))
  have hch := chain_e k L 0 k (by omega) (encR L (v + 1))
  have h1 := run_trans (evenLadder k) hinc' hrs
  have h2 := run_trans (evenLadder k) h1 hch
  have hlen : t + 1 + (t + 2 + 1) + 2*k*(L + 1) = roundCost k L v := by
    unfold roundCost
    rw [ht]
    omega
  rw [hlen] at h2
  have hval : 2*(0+k)+1 = 2*k+1 := by omega
  have hc : (⟨⟨2*(0+k)+1, by omega⟩, L, toList (encR L (v + 1))⟩ : Config (2*k+2))
      = (⟨⟨2*k+1, by omega⟩, L, toList (encR L (v + 1))⟩ : Config (2*k+2)) :=
    cfg_eq (Fin.ext hval) rfl rfl
  rw [hc] at h2
  exact h2

/-- `sumCost k L v` is the total length of the first `v` rounds. -/
private def sumCost (k L : Nat) : Nat → Nat
  | 0 => 0
  | v + 1 => sumCost k L v + roundCost k L v

private theorem iterate (k L v : Nat) (hk : 1 ≤ k) (hL : 1 ≤ L) (hv : v ≤ 2^L - 1) :
    run (evenLadder k) (sumCost k L v) (Dcfg k L 0) = some (Dcfg k L v) := by
  induction v with
  | zero => rfl
  | succ v ih =>
    have hp := ih (by omega)
    have hs := round_step k L v hk hL (by omega)
    exact run_trans (evenLadder k) hp hs

/-- Overflow, backwards parameterisation. -/
private theorem overflow_aux (k L p : Nat) (hp : p < L) :
    run (evenLadder k) (p + 1)
      (⟨⟨2*k+1, by omega⟩, p + 1, toList (tapeLeft L p (2^(p+1) - 1))⟩ : Config (2*k+2)) =
      some ⟨⟨2*k+1, by omega⟩, 0, toList (fun _ : Fin L => (0 : Fin 2))⟩ := by
  induction p with
  | zero =>
    have hlt : (0 : Nat) < L := hp
    have hcell : (tapeLeft L 0 (2^(0+1) - 1) ⟨0, hlt⟩).val = 1 := by
      rw [tapeLeft_cell hlt, bitOf_zero_val]
    have hread : read (⟨⟨2*k+1, by omega⟩, 0 + 1, toList (tapeLeft L 0 (2^(0+1) - 1))⟩ :
        Config (2*k+2)) = .work (tapeLeft L 0 (2^(0+1) - 1) ⟨0, hlt⟩) := by
      have := read_toList_work (q := 2*k+2) (⟨2*k+1, by omega⟩ : Fin (2*k+2)) 0 hlt
        (tapeLeft L 0 (2^(0+1) - 1))
      rwa [show 0 + 1 = 0 + 1 from rfl] at this
    rw [run_one_eq, step_work_left (evenLadder k) (⟨2*k+1, by omega⟩) (0 + 1)
      (toList (tapeLeft L 0 (2^(0+1) - 1))) _ (⟨2*k+1, by omega⟩) ⟨0, by decide⟩ hread
      (δ_inc_one k _ hcell) (by omega), Option.some.injEq]
    have hfun : upd (tapeLeft L 0 (2^(0+1) - 1)) ⟨0, hlt⟩ ⟨0, by decide⟩
        = (fun _ : Fin L => (0 : Fin 2)) := by
      funext i
      rw [upd]
      by_cases hi : i.val = 0
      · have hie : i = ⟨0, hlt⟩ := Fin.ext hi
        rw [if_pos hie]
        rfl
      · have hne : i ≠ ⟨0, hlt⟩ := by intro h; rw [h] at hi; exact hi rfl
        rw [if_neg hne]
        have hpos : 0 < i.val := by omega
        exact tapeLeft_apply_gt i hpos
    refine cfg_eq rfl (by omega) ?_
    have hset : (toList (tapeLeft L 0 (2^(0+1) - 1))).set (0 + 1 - 1) (⟨0, by decide⟩ : Fin 2)
        = toList (upd (tapeLeft L 0 (2^(0+1) - 1)) ⟨0, hlt⟩ ⟨0, by decide⟩) := by
      rw [show (0 : Nat) + 1 - 1 = 0 by omega]
      exact toList_set (tapeLeft L 0 (2^(0+1) - 1)) ⟨0, hlt⟩ ⟨0, by decide⟩
    rw [hset]
    exact congrArg toList hfun
  | succ p ih =>
    have hpL : p + 1 < L := hp
    have hcell : (tapeLeft L (p + 1) (2^((p+1)+1) - 1) ⟨p + 1, hpL⟩).val = 1 := by
      rw [tapeLeft_cell hpL, bitOf_zero_val]
      have h2 : (2 : Nat)^((p+1)+1) = 2^(p+1) * 2 := Nat.pow_succ 2 (p+1)
      have hpos : 1 ≤ 2^(p+1) := Nat.two_pow_pos (p+1)
      omega
    have hodd : (2^((p+1)+1) - 1) % 2 = 1 := by
      have h2 : (2 : Nat)^((p+1)+1) = 2^(p+1) * 2 := Nat.pow_succ 2 (p+1)
      have hpos : 1 ≤ 2^(p+1) := Nat.two_pow_pos (p+1)
      omega
    have hdiv : (2^((p+1)+1) - 1) / 2 = 2^(p+1) - 1 := by
      have h := div_two_pow_sub_one ((p+1)+1) 1 (by omega)
      simpa using h
    have hread : read (⟨⟨2*k+1, by omega⟩, (p + 1) + 1,
        toList (tapeLeft L (p + 1) (2^((p+1)+1) - 1))⟩ : Config (2*k+2)) =
        .work (tapeLeft L (p + 1) (2^((p+1)+1) - 1) ⟨p + 1, hpL⟩) := by
      have := read_toList_work (q := 2*k+2) (⟨2*k+1, by omega⟩ : Fin (2*k+2)) (p + 1) hpL
        (tapeLeft L (p + 1) (2^((p+1)+1) - 1))
      rwa [show p + 1 + 1 = (p + 1) + 1 from rfl] at this
    have hfirst : run (evenLadder k) 1
        (⟨⟨2*k+1, by omega⟩, (p + 1) + 1, toList (tapeLeft L (p + 1) (2^((p+1)+1) - 1))⟩ :
          Config (2*k+2)) =
        some ⟨⟨2*k+1, by omega⟩, p + 1, toList (tapeLeft L p (2^(p+1) - 1))⟩ := by
      rw [run_one_eq, step_work_left (evenLadder k) (⟨2*k+1, by omega⟩) ((p + 1) + 1)
        (toList (tapeLeft L (p + 1) (2^((p+1)+1) - 1))) _ (⟨2*k+1, by omega⟩) ⟨0, by decide⟩
        hread (δ_inc_one k _ hcell) (by omega), Option.some.injEq]
      have hset : (toList (tapeLeft L (p + 1) (2^((p+1)+1) - 1))).set ((p + 1) + 1 - 1)
            (⟨0, by decide⟩ : Fin 2)
          = toList (tapeLeft L p (2^(p+1) - 1)) := by
        have hset1 : (toList (tapeLeft L (p + 1) (2^((p+1)+1) - 1))).set ((p + 1) + 1 - 1)
              (⟨0, by decide⟩ : Fin 2)
            = toList (upd (tapeLeft L (p + 1) (2^((p+1)+1) - 1)) ⟨p + 1, hpL⟩ ⟨0, by decide⟩) := by
          rw [show (p + 1) + 1 - 1 = p + 1 by omega]
          exact toList_set (tapeLeft L (p + 1) (2^((p+1)+1) - 1)) ⟨p + 1, hpL⟩ ⟨0, by decide⟩
        rw [hset1]
        rw [show upd (tapeLeft L (p + 1) (2^((p+1)+1) - 1)) ⟨p + 1, hpL⟩ ⟨0, by decide⟩
            = tapeLeft L (p + 1 - 1) ((2^((p+1)+1) - 1) / 2) from
          tapeLeft_update_odd L (p + 1) (2^((p+1)+1) - 1) hpL (by omega) hodd]
        rw [hdiv, show p + 1 - 1 = p by omega]
      refine cfg_eq rfl (by omega) hset
    have hrest := ih (by omega)
    have h := run_trans (evenLadder k) hfirst hrest
    rwa [show 1 + (p + 1) = p + 1 + 1 by omega] at h

/-- Overflow from the full all-ones encoding. -/
private theorem overflow (k L : Nat) (hL : 1 ≤ L) :
    run (evenLadder k) ((L - 1) + 1) (Dcfg k L (2^L - 1)) =
      some ⟨⟨2*k+1, by omega⟩, 0, toList (fun _ : Fin L => (0 : Fin 2))⟩ := by
  have h := overflow_aux k L (L - 1) (by omega)
  have hstart : Dcfg k L (2^L - 1) =
      (⟨⟨2*k+1, by omega⟩, (L - 1) + 1,
        toList (tapeLeft L (L - 1) (2^((L-1)+1) - 1))⟩ : Config (2*k+2)) := by
    refine cfg_eq rfl (by omega) ?_
    rw [show (L - 1) + 1 = L by omega, tapeLeft_top]
  rw [hstart]
  exact h

/-! ## The valuation sum -/

private theorem trailingOnes_zero : trailingOnes 0 = 0 := by
  rw [trailingOnes, if_pos (by decide : (0 : Nat) % 2 = 0)]

private theorem trailingOnes_two_mul (w : Nat) : trailingOnes (2*w) = 0 := by
  have h : (2*w) % 2 = 0 := by omega
  rw [trailingOnes, if_pos h]

private theorem trailingOnes_two_mul_add_one (w : Nat) :
    trailingOnes (2*w + 1) = trailingOnes w + 1 := by
  have hne : ¬ ((2*w + 1) % 2 = 0) := by omega
  have h1 : trailingOnes (2*w + 1) = trailingOnes ((2*w + 1) / 2) + 1 := by
    rw [trailingOnes, if_neg hne]
  rw [h1, show (2*w + 1) / 2 = w by omega]

/-- `tauSum m = Σ_{v < m} trailingOnes v`. -/
private def tauSum : Nat → Nat
  | 0 => 0
  | m + 1 => tauSum m + trailingOnes m

private theorem tauSum_two_mul (m : Nat) : tauSum (2*m) = tauSum m + m := by
  induction m with
  | zero => simp [tauSum]
  | succ m ih =>
    have h2 : 2*(m+1) = (2*m + 1) + 1 := by omega
    rw [h2]
    show tauSum (2*m + 1) + trailingOnes (2*m + 1) = tauSum (m+1) + (m+1)
    rw [trailingOnes_two_mul_add_one]
    show (tauSum (2*m) + trailingOnes (2*m)) + (trailingOnes m + 1)
      = (tauSum m + trailingOnes m) + (m+1)
    rw [trailingOnes_two_mul, ih]
    omega

private theorem tauSum_pow_two (L : Nat) : tauSum (2^L) = 2^L - 1 := by
  induction L with
  | zero =>
    show tauSum (0 + 1) = (2 : Nat)^0 - 1
    show tauSum 0 + trailingOnes 0 = 2^0 - 1
    rw [trailingOnes_zero]
    rfl
  | succ L ih =>
    have h2 : (2 : Nat)^(L+1) = 2*2^L := by rw [Nat.pow_succ]; omega
    rw [h2, tauSum_two_mul, ih]
    have hpos : 1 ≤ 2^L := Nat.two_pow_pos L
    omega

private theorem trailingOnes_all_ones (L : Nat) : trailingOnes (2^L - 1) = L := by
  induction L with
  | zero => show trailingOnes ((2 : Nat)^0 - 1) = 0; exact trailingOnes_zero
  | succ L ih =>
    have h2 : (2 : Nat)^(L+1) - 1 = 2*(2^L - 1) + 1 := by
      have h3 : (2 : Nat)^(L+1) = 2^L * 2 := Nat.pow_succ 2 L
      have hpos : 1 ≤ 2^L := Nat.two_pow_pos L
      omega
    rw [h2, trailingOnes_two_mul_add_one, ih]

/-- `Σ_{v < 2^L - 1} τ(v) = 2^L - L - 1`. -/
private theorem tauSum_pow (L : Nat) : tauSum (2^L - 1) = 2^L - L - 1 := by
  have hsplit : tauSum (2^L) = tauSum (2^L - 1) + trailingOnes (2^L - 1) := by
    have hpos : 1 ≤ 2^L := Nat.two_pow_pos L
    have h2 : (2 : Nat)^L = (2^L - 1) + 1 := by omega
    rw [h2]
    rfl
  rw [trailingOnes_all_ones, tauSum_pow_two] at hsplit
  omega

private theorem sumCost_eq (k L m : Nat) :
    sumCost k L m = 2 * tauSum m + m * (4 + 2*k*(L + 1)) := by
  induction m with
  | zero => simp [sumCost, tauSum]
  | succ m ih =>
    have h1 : sumCost k L (m+1) = sumCost k L m + (2 * trailingOnes m + (4 + 2*k*(L + 1))) := rfl
    rw [h1, ih]
    have h2 : tauSum (m+1) = tauSum m + trailingOnes m := rfl
    rw [h2, Nat.add_mul, Nat.one_mul, Nat.mul_add 2 (tauSum m) (trailingOnes m)]
    omega

/-! ## The runtime theorem -/

/-- **The even sweep-ladder runtime.** On the blank tape of length `L ≥ 1` the machine
`evenLadder k` runs `((2k)·L + (2k+6))·2^L − 5` steps and halts. -/
theorem evenLadder_halts (k L : Nat) (hk : 1 ≤ k) (hL : 1 ≤ L) :
    HaltsAt (evenLadder k) (bbStartL (2*k+2) L (by omega))
      (((2*k)*L + (2*k+6))*2^L - 5) := by
  have hinit : bbStartL (2*k+2) L (by omega) =
      (⟨⟨0, by omega⟩, 1, toList (encR L 0)⟩ : Config (2*k+2)) := by
    rw [encR_zero]
    refine cfg_eq rfl rfl ?_
    apply List.ext_getElem
    · rw [toList_length, List.length_replicate]
    · intro i hi1 hi2
      rw [toList_getElem (fun _ : Fin L => (⟨0, by decide⟩ : Fin 2)) i
        (by rw [List.length_replicate] at hi1; exact hi1)]
      rw [List.getElem_replicate]
      rfl
  have h1 := to_increment k L (encR L 0)
  have h2 := iterate k L (2^L - 1) hk hL (Nat.le_refl _)
  have h3 := overflow k L hL
  have ha := run_trans (evenLadder k) h1 h2
  have hb := run_trans (evenLadder k) ha h3
  rw [sumCost_eq k L (2^L - 1), tauSum_pow L] at hb
  have hA2 : 2^L - L - 1 + (L + 1) = 2^L := by
    have h := Nat.lt_two_pow_self (n := L)
    omega
  have hB : 2^L - 1 = (2^L - L - 1) + L := by
    have h := Nat.lt_two_pow_self (n := L)
    omega
  have hk1 : 2*k*(L+1) = 2*k*L + 2*k := by rw [Nat.mul_add (2*k) L 1, Nat.mul_one]
  have hCOST : 4 + 2*k*(L+1) = (2*k)*L + (2*k+6) - 2 := by omega
  have hP : (2*k+1)*(L+1) = ((2*k)*L + (2*k+6)) + L - 5 := by
    rw [Nat.add_mul, Nat.one_mul, hk1]
    omega
  have hMpos : 1 ≤ (2*k)*L + (2*k+6) := by omega
  have hL1 : (L - 1) + 1 = L := by omega
  -- the length computation
  have hC2 : (2*k+1)*(L+1) = (4 + 2*k*(L+1)) + L - 3 := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hCdef : ((2*k)*L + (2*k+6)) = (4 + 2*k*(L+1)) + 2 := by
    rw [show 2*k*(L+1) = 2*k*L + 2*k from by rw [Nat.mul_add (2*k) L 1, Nat.mul_one]]
    omega
  have hXL : L + 1 ≤ 2^L := by
    have h := Nat.lt_two_pow_self (n := L)
    omega
  have hCA : 4 + 2*k*(L+1) ≤ (4 + 2*k*(L+1)) * 2^L :=
    Nat.le_mul_of_pos_right (4 + 2*k*(L+1)) (Nat.two_pow_pos L)
  have hQ2 : 2 * (2^L - L - 1) = 2 * 2^L - 2 * (L + 1) := by
    rw [show 2^L - L - 1 = 2^L - (L + 1) by omega, Nat.mul_sub_left_distrib]
  have hlen : (2*k+1)*(L+1)
        + (2 * (2^L - L - 1) + (2^L - 1) * (4 + 2*k*(L + 1))) + ((L - 1) + 1)
      = (((2*k)*L + (2*k+6))*2^L) - 5 := by
    rw [hC2, hL1, hQ2]
    have hfac : (2^L - 1) * (4 + 2*k*(L+1))
        = (4 + 2*k*(L+1)) * 2^L - (4 + 2*k*(L+1)) := by
      rw [Nat.mul_comm, Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [hfac]
    rw [hCdef, Nat.add_mul (4 + 2*k*(L+1)) 2 (2^L)]
    omega
  rw [hinit]
  refine ⟨⟨⟨2*k+1, by omega⟩, 0, toList (fun _ : Fin L => (0 : Fin 2))⟩, ?_, ?_⟩
  · rw [← hlen]
    exact hb
  · show step (evenLadder k)
      ⟨⟨2*k+1, by omega⟩, 0, toList (fun _ : Fin L => (0 : Fin 2))⟩ = none
    unfold step
    rw [read_toList_lend (q := 2*k+2) (⟨2*k+1, by omega⟩ : Fin (2*k+2))
      (fun _ : Fin L => (0 : Fin 2)), δ_inc_lend]

end DLBAParity.Solved
