import DLBAParity.Lemmas

/-!
# Lower bound for the DLBA busy beaver: the odd sweep-ladder machine

Port of the sweep-ladder family (`dlba_work/lean/DLBASweepLadder.lean`, no-stay model)
to the `DLBAParity` model: `oddLadder k` (`2k+1` states) runs on a blank tape of length
`L` for `((2k)(L+1) + 2)·2^L + L − 2` steps and halts. At `L = 2k+1` this gives
`((2k)(2k+2) + 2)·2^(2k+1) + 2k − 1 = (n² + 1)·2^n + n − 2` for `n = 2k+1`.
-/

namespace DLBAParity.Solved

open DLBAParity

/-- Bit `i` of `v`. -/
def bitOf (v i : Nat) : Fin 2 := ⟨(v / 2^i) % 2, Nat.mod_lt _ (by decide)⟩

/-- The tape holding bits `j..L-1` of `u` in cells `j..L-1` and zeros in cells `0..j-1`. -/
private def tapeShift (L j u : Nat) : Fin L → Fin 2 :=
  fun i => if i.val < j then ⟨0, by decide⟩ else bitOf u (i.val - j)

/-- The tape encoding `v` in binary, cell `j` holding bit `j-1` of `v`. -/
private def enc (L v : Nat) : Fin L → Fin 2 := tapeShift L 0 v

/-- Number of trailing 1-bits of `u`. -/
def trailingOnes (u : Nat) : Nat :=
  if u % 2 = 0 then 0 else trailingOnes (u / 2) + 1
termination_by u
decreasing_by
  have : u % 2 = 1 := by omega
  omega

/-! ### Bit arithmetic -/

theorem my_mulsub1 (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) : a * b - 1 = a * (b - 1) + (a - 1) := by
  have hle : a ≤ a * b := Nat.le_mul_of_pos_right a hb
  rw [Nat.mul_sub_left_distrib]
  omega

theorem div_two_pow_sub_one (m i : Nat) (h : i ≤ m) : (2^m - 1) / 2^i = 2^(m-i) - 1 := by
  have h1 : 2^m = 2^i * 2^(m-i) := by rw [← Nat.pow_add]; congr 1; omega
  have hpos : 1 ≤ 2^(m-i) := Nat.one_le_two_pow
  have h2 : 2^i * 2^(m-i) - 1 = 2^i * (2^(m-i) - 1) + (2^i - 1) :=
    my_mulsub1 (2^i) (2^(m-i)) (Nat.one_le_two_pow) hpos
  have hlt : 2^i - 1 < 2^i := by have := Nat.two_pow_pos i; omega
  rw [h1, h2, Nat.mul_add_div (Nat.two_pow_pos i), Nat.div_eq_of_lt hlt, Nat.add_zero]

theorem div_two_pow_of_even (u k : Nat) (hu : u % 2 = 0) (hk : 1 ≤ k) :
    (u+1) / 2^k = u / 2^k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
  induction j with
  | zero => simp only [Nat.pow_succ, Nat.pow_zero]; omega
  | succ j ih =>
    have h2 : 2^(j+1+1) = 2^(j+1) * 2 := Nat.pow_succ 2 (j+1)
    rw [h2, ← Nat.div_div_eq_div_mul (u+1) (2^(j+1)) 2, ← Nat.div_div_eq_div_mul u (2^(j+1)) 2,
      ih (by omega)]

theorem div_two_pow_succ_eq (u k : Nat) : u / 2^(k+1) = (u/2) / 2^k := by
  rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, ← Nat.div_div_eq_div_mul]

theorem bitOf_zero_val (v : Nat) : (bitOf v 0).val = v % 2 := by
  show (v / 2^0) % 2 = v % 2
  rw [Nat.pow_zero, Nat.div_one]

theorem bitOf_zero (v : Nat) : bitOf v 0 = ⟨v % 2, Nat.mod_lt _ (by decide)⟩ :=
  Fin.ext (bitOf_zero_val v)

theorem bitOf_succ (u i : Nat) : bitOf u (i + 1) = bitOf (u / 2) i := by
  apply Fin.ext
  show (u / 2^(i+1)) % 2 = ((u/2) / 2^i) % 2
  rw [div_two_pow_succ_eq]

theorem bitOf_add_one_even (u i : Nat) (hu : u % 2 = 0) (hi : 1 ≤ i) :
    bitOf (u + 1) i = bitOf u i := by
  apply Fin.ext
  show ((u+1) / 2^i) % 2 = (u / 2^i) % 2
  rw [div_two_pow_of_even u i hu hi]

theorem bitOf_add_one_odd (u i : Nat) (hu : u % 2 = 1) :
    bitOf (u + 1) (i + 1) = bitOf (u / 2 + 1) i := by
  apply Fin.ext
  show ((u+1) / 2^(i+1)) % 2 = ((u/2+1) / 2^i) % 2
  have h2 : u + 1 = 2 * (u/2 + 1) := by omega
  rw [h2, Nat.pow_succ, Nat.mul_comm (2^i) 2]
  have hmul : 2 * (u / 2 + 1) / (2 * 2^i) = (u / 2 + 1) / 2^i :=
    Nat.mul_div_mul_left (u / 2 + 1) (2^i) (by decide)
  rw [hmul]

/-! ### `trailingOnes` basics -/

theorem trailingOnes_zero_mod (u : Nat) (h : trailingOnes u = 0) : u % 2 = 0 := by
  have hmod : u % 2 = 0 ∨ u % 2 = 1 := by
    have := Nat.mod_lt u (by decide : 0 < 2)
    omega
  rcases hmod with h0 | h1
  · exact h0
  · exfalso
    have hne : ¬ (u % 2 = 0) := by omega
    have h1' : trailingOnes u = trailingOnes (u / 2) + 1 := by
      rw [trailingOnes]; rw [if_neg hne]
    omega

theorem trailingOnes_succ (u t : Nat) (h : trailingOnes u = t + 1) :
    u % 2 = 1 ∧ trailingOnes (u / 2) = t := by
  have hne : ¬ (u % 2 = 0) := by
    intro hc
    have h1 : trailingOnes u = 0 := by rw [trailingOnes]; rw [if_pos hc]
    omega
  have h1 : trailingOnes u = trailingOnes (u / 2) + 1 := by
    rw [trailingOnes]; rw [if_neg hne]
  have h2 : u % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one u with hc | hc
    · exact absurd hc hne
    · exact hc
  exact ⟨h2, by omega⟩

theorem trailingOnes_ge (u : Nat) : 2 ^ (trailingOnes u) - 1 ≤ u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases hc : u % 2 = 0
    · have h0 : trailingOnes u = 0 := by rw [trailingOnes]; rw [if_pos hc]
      rw [h0]
      simp
    · have hc1 : u % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one u with h | h
        · exact absurd h hc
        · exact h
      have hu : trailingOnes u = trailingOnes (u / 2) + 1 := by
        rw [trailingOnes]; rw [if_neg hc]
      have hlt : u / 2 < u := by omega
      have hih := ih (u / 2) hlt
      have hdiv : u = 2 * (u / 2) + 1 := by omega
      rw [hu, Nat.pow_succ]
      omega

/-! ### Tapes -/

private theorem tapeShift_apply_lt {L j u : Nat} (i : Fin L) (h : i.val < j) :
    tapeShift L j u i = ⟨0, by decide⟩ := by
  show (if i.val < j then (⟨0, by decide⟩ : Fin 2) else bitOf u (i.val - j)) = ⟨0, by decide⟩
  rw [if_pos h]

private theorem tapeShift_apply_ge {L j u : Nat} (i : Fin L) (h : j ≤ i.val) :
    tapeShift L j u i = bitOf u (i.val - j) := by
  show (if i.val < j then (⟨0, by decide⟩ : Fin 2) else bitOf u (i.val - j)) = bitOf u (i.val - j)
  rw [if_neg (by omega)]

private theorem tapeShift_cell {L j u : Nat} (hj : j < L) :
    tapeShift L j u ⟨j, hj⟩ = bitOf u 0 := by
  rw [tapeShift_apply_ge _ (by show j ≤ j; omega)]
  show bitOf u (j - j) = bitOf u 0
  rw [show j - j = 0 by omega]

private theorem tapeShift_all_zero {L j : Nat} (h : L ≤ j) :
    tapeShift L j 0 = fun _ => ⟨0, by decide⟩ := by
  funext i
  rw [tapeShift_apply_lt i (by omega)]

private theorem enc_apply {L v : Nat} (i : Fin L) : enc L v i = bitOf v i.val := by
  show (if i.val < 0 then (⟨0, by decide⟩ : Fin 2) else bitOf v (i.val - 0)) = bitOf v i.val
  rw [if_neg (by omega)]
  rfl

private theorem enc_zero (L : Nat) : enc L 0 = fun _ => ⟨0, by decide⟩ := by
  funext i
  rw [enc_apply]
  apply Fin.ext
  show (0 / 2^i.val) % 2 = 0
  simp

private theorem enc_all_ones (L : Nat) : enc L (2^L - 1) = fun _ => ⟨1, by decide⟩ := by
  funext i
  rw [enc_apply]
  apply Fin.ext
  show ((2^L - 1) / 2^i.val) % 2 = 1
  by_cases hi0 : i.val = 0
  · -- bit 0
    have hL1 : 1 ≤ L := by omega
    rw [hi0, Nat.pow_zero, Nat.div_one]
    have h2 : 2^L = 2 * 2^(L-1) := by
      have hLy : L = (L - 1) + 1 := by omega
      calc 2^L = 2^((L-1)+1) := by rw [show (L - 1) + 1 = L by omega]
        _ = 2^(L-1) * 2 := Nat.pow_succ 2 (L-1)
        _ = 2 * 2^(L-1) := Nat.mul_comm _ _
    have hp := Nat.two_pow_pos (L - 1)
    omega
  · have hpos : 1 ≤ i.val := by omega
    have hile : i.val ≤ L := by omega
    rw [div_two_pow_sub_one L i.val hile]
    have h2 : 2^(L - i.val) = 2 * 2^(L - i.val - 1) := by
      have hLy : L - i.val = (L - i.val - 1) + 1 := by omega
      calc 2^(L - i.val) = 2^((L - i.val - 1) + 1) := by rw [show (L - i.val - 1) + 1 = L - i.val by omega]
        _ = 2^(L - i.val - 1) * 2 := Nat.pow_succ 2 (L - i.val - 1)
        _ = 2 * 2^(L - i.val - 1) := Nat.mul_comm _ _
    have hp := Nat.two_pow_pos (L - i.val - 1)
    omega

/-- Overwrite one entry of a tape function. -/
def upd {L : Nat} (f : Fin L → Fin 2) (i : Fin L) (b : Fin 2) : Fin L → Fin 2 :=
  fun j => if j = i then b else f j

theorem upd_same {L : Nat} (f : Fin L → Fin 2) (i : Fin L) (b : Fin 2) :
    upd f i b i = b := by
  simp [upd]

theorem upd_ne {L : Nat} (f : Fin L → Fin 2) {i j : Fin L} (h : j ≠ i) (b : Fin 2) :
    upd f i b j = f j := by
  simp [upd, h]

/-- Even `u`: the counter's write of `1` into its cell flips bit 0 from `0` to `1`. -/
private theorem tapeShift_update_even (L j u : Nat) (hj : j < L) (hu : u % 2 = 0) :
    upd (tapeShift L j u) ⟨j, hj⟩ ⟨1, by decide⟩ = tapeShift L j (u + 1) := by
  funext i
  by_cases heq : i = ⟨j, hj⟩
  · rw [heq, upd_same, tapeShift_apply_ge _ (by simp)]
    show (⟨1, by decide⟩ : Fin 2) = bitOf (u + 1) (((⟨j, hj⟩ : Fin L).val) - j)
    rw [show ((⟨j, hj⟩ : Fin L).val) - j = 0 by simp, bitOf_zero]
    apply Fin.ext
    show 1 = (u + 1) % 2
    omega
  · rw [upd_ne _ heq]
    by_cases hlt : i.val < j
    · rw [tapeShift_apply_lt i hlt, tapeShift_apply_lt i hlt]
    · have hne : i.val ≠ j := by intro h; exact heq (Fin.ext h)
      rw [tapeShift_apply_ge i (by omega), tapeShift_apply_ge i (by omega)]
      exact (bitOf_add_one_even u (i.val - j) hu (by omega)).symm

/-- Odd `u`: the counter flips bit 0 from `1` to `0` and carries into the shifted tape. -/
private theorem tapeShift_update_odd (L j u : Nat) (hj : j < L) (_hu : u % 2 = 1) :
    upd (tapeShift L j u) ⟨j, hj⟩ ⟨0, by decide⟩ = tapeShift L (j + 1) (u / 2) := by
  funext i
  by_cases heq : i = ⟨j, hj⟩
  · rw [heq, upd_same, tapeShift_apply_lt (⟨j, hj⟩ : Fin L) (by simp)]
  · rw [upd_ne _ heq]
    by_cases hlt : i.val < j
    · rw [tapeShift_apply_lt i hlt, tapeShift_apply_lt i (by omega)]
    · have hne : i.val ≠ j := by
        intro hv; exact heq (Fin.ext hv)
      rw [tapeShift_apply_ge i (by omega), tapeShift_apply_ge i (by omega)]
      calc bitOf u (i.val - j) = bitOf u ((i.val - j - 1) + 1) := by congr 1; omega
        _ = bitOf (u / 2) (i.val - j - 1) := bitOf_succ u (i.val - j - 1)
        _ = bitOf (u / 2) (i.val - (j + 1)) := by congr 1

/-- Odd `u`: after the carry the shifted tape encodes `u + 1`. -/
private theorem tapeShift_odd_tape (L j u : Nat) (hu : u % 2 = 1) :
    tapeShift L (j + 1) (u / 2 + 1) = tapeShift L j (u + 1) := by
  funext i
  by_cases h1 : i.val < j
  · rw [tapeShift_apply_lt i (by omega), tapeShift_apply_lt i h1]
  · by_cases h2 : i.val = j
    · rw [tapeShift_apply_lt i (by omega), tapeShift_apply_ge i (by omega)]
      show (⟨0, by decide⟩ : Fin 2) = bitOf (u + 1) (i.val - j)
      rw [show i.val - j = 0 by omega, bitOf_zero]
      apply Fin.ext
      show 0 = (u + 1) % 2
      omega
    · rw [tapeShift_apply_ge i (by omega), tapeShift_apply_ge i (by omega)]
      calc bitOf (u / 2 + 1) (i.val - (j + 1)) = bitOf (u / 2 + 1) (i.val - j - 1) := by
              congr 1
        _ = bitOf (u + 1) ((i.val - j - 1) + 1) := (bitOf_add_one_odd u (i.val - j - 1) hu).symm
        _ = bitOf (u + 1) (i.val - j) := by congr 1; omega



/-! ## The tape list of a bit function, and the ladder machine -/

def toList {L : Nat} (f : Fin L → Fin 2) : List (Fin 2) :=
  (List.finRange L).map f

theorem toList_length {L : Nat} (f : Fin L → Fin 2) : (toList f).length = L := by
  simp [toList]

theorem toList_getElem {L : Nat} (f : Fin L → Fin 2) (i : Nat) (hi : i < L) :
    (toList f)[i]'(by rw [toList_length]; exact hi) = f ⟨i, hi⟩ := by
  unfold toList
  rw [List.getElem_map]
  congr 1
  apply Fin.ext
  rw [List.getElem_finRange]
  rfl

theorem toList_inj {L : Nat} {f g : Fin L → Fin 2} (h : toList f = toList g) : f = g := by
  funext i
  have := congrArg (fun l => l[i.val]?) h
  have h1 : (toList f)[i.val]? = some (f i) := by
    rw [List.getElem?_eq_getElem (by rw [toList_length]; exact i.isLt)]
    rw [toList_getElem f i.val i.isLt]
  have h2 : (toList g)[i.val]? = some (g i) := by
    rw [List.getElem?_eq_getElem (by rw [toList_length]; exact i.isLt)]
    rw [toList_getElem g i.val i.isLt]
  rw [h1, h2] at this
  exact Option.some.inj this

theorem toList_set {L : Nat} (f : Fin L → Fin 2) (i : Fin L) (b : Fin 2) :
    (toList f).set i.val b = toList (upd f i b) := by
  apply List.ext_getElem
  · rw [List.length_set, toList_length, toList_length]
  · intro j hj1 hj2
    rw [List.length_set, toList_length] at hj1
    by_cases hji : j = i.val
    · subst hji
      rw [List.getElem_set_self]
      rw [toList_getElem (upd f i b) i.val i.isLt]
      simp [upd]
    · rw [List.getElem_set_ne (by omega : i.val ≠ j)]
      rw [toList_getElem f j hj1]
      rw [toList_length] at hj2
      rw [toList_getElem (upd f i b) j hj2]
      have hne : (⟨j, hj1⟩ : Fin L) ≠ i := by
        intro h
        exact hji (congrArg Fin.val h)
      rw [upd_ne f hne]

theorem toList_set_self {L : Nat} (f : Fin L → Fin 2) (i : Fin L) :
    (toList f).set i.val (f i) = toList f := by
  rw [toList_set]
  congr 1
  funext j
  by_cases h : j = i
  · subst h; simp [upd]
  · simp [upd, h]

/-- The tape reading of a configuration with list tape `toList f` at head `h + 1`. -/
theorem read_toList_work {q L : Nat} (s : Fin q) (j : Nat) (hj : j < L)
    (f : Fin L → Fin 2) :
    read (⟨s, j + 1, toList f⟩ : Config q) = .work (f ⟨j, hj⟩) := by
  unfold read
  have h0 : ¬ (j + 1 = 0) := by omega
  simp only [h0, ↓reduceIte]
  have hget : (toList f)[j + 1 - 1]? = some (f ⟨j, hj⟩) := by
    rw [show j + 1 - 1 = j by omega]
    rw [List.getElem?_eq_getElem (by rw [toList_length]; exact hj)]
    rw [toList_getElem f j hj]
  rw [hget]

theorem read_toList_lend {q L : Nat} (s : Fin q) (f : Fin L → Fin 2) :
    read (⟨s, 0, toList f⟩ : Config q) = .lend := by
  unfold read
  simp

theorem read_toList_rend {q L : Nat} (s : Fin q) (f : Fin L → Fin 2) :
    read (⟨s, L + 1, toList f⟩ : Config q) = .rend := by
  unfold read
  have h0 : ¬ (L + 1 = 0) := by omega
  simp only [h0, ↓reduceIte]
  have hnone : (toList f)[L + 1 - 1]? = none := by
    rw [show L + 1 - 1 = L by omega]
    rw [List.getElem?_eq_none (by rw [toList_length]; omega)]
  rw [hnone]

/-- The odd sweep-ladder machine: `2*k+1` states; even states sweep right, odd states
sweep left, state `2*k` is the increment state (clear ones to the right, write a one and
turn left into state 0 on the first zero; halting on an endmarker). -/
def oddLadder (k : Nat) : Machine (2*k + 1) where
  δ := fun q cell =>
    if hq : q.val = 2*k then
      match cell with
      | .work a =>
          if ha : a.val = 1 then
            some (q, .work ⟨0, by decide⟩, .R)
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

private theorem δ_even_work (k i : Nat) (hi : i < 2*k) (hev : i % 2 = 0) (a : Fin 2) :
    (oddLadder k).δ (⟨i, by omega⟩ : Fin (2*k+1)) (.work a) =
      some (⟨i, by omega⟩, .work a, .R) := by
  show (oddLadder k).δ _ _ = _
  unfold oddLadder
  have h1 : ¬ (i = 2*k) := by omega
  simp only [h1, dif_neg, not_false_eq_true, hev, dif_pos]

private theorem δ_even_rend (k i : Nat) (hi : i < 2*k) (hev : i % 2 = 0) :
    (oddLadder k).δ (⟨i, by omega⟩ : Fin (2*k+1)) .rend =
      some (⟨i+1, by omega⟩, .rend, .L) := by
  show (oddLadder k).δ _ _ = _
  unfold oddLadder
  have h1 : ¬ (i = 2*k) := by omega
  simp only [h1, dif_neg, not_false_eq_true, hev, dif_pos]

private theorem δ_odd_work (k i : Nat) (hi : i < 2*k) (hodd : i % 2 = 1) (a : Fin 2) :
    (oddLadder k).δ (⟨i, by omega⟩ : Fin (2*k+1)) (.work a) =
      some (⟨i, by omega⟩, .work a, .L) := by
  show (oddLadder k).δ _ _ = _
  unfold oddLadder
  have h1 : ¬ (i = 2*k) := by omega
  simp only [h1, dif_neg, not_false_eq_true, hodd]
  rfl

private theorem δ_odd_lend (k i : Nat) (hi : i < 2*k) (hodd : i % 2 = 1) :
    (oddLadder k).δ (⟨i, by omega⟩ : Fin (2*k+1)) .lend =
      some (⟨i+1, by omega⟩, .lend, .R) := by
  show (oddLadder k).δ _ _ = _
  unfold oddLadder
  have h1 : ¬ (i = 2*k) := by omega
  simp only [h1, dif_neg, not_false_eq_true, hodd]
  rfl

private theorem δ_inc_one (k : Nat) (a : Fin 2) (ha : a.val = 1) :
    (oddLadder k).δ (⟨2*k, by omega⟩ : Fin (2*k+1)) (.work a) =
      some (⟨2*k, by omega⟩, .work ⟨0, by decide⟩, .R) := by
  show (oddLadder k).δ _ _ = _
  unfold oddLadder
  simp [ha]

private theorem δ_inc_zero (k : Nat) (a : Fin 2) (ha : a.val = 0) :
    (oddLadder k).δ (⟨2*k, by omega⟩ : Fin (2*k+1)) (.work a) =
      some (⟨0, by omega⟩, .work ⟨1, by decide⟩, .L) := by
  show (oddLadder k).δ _ _ = _
  unfold oddLadder
  have h1 : ¬ (a.val = 1) := by omega
  simp [h1]

private theorem δ_inc_rend (k : Nat) :
    (oddLadder k).δ (⟨2*k, by omega⟩ : Fin (2*k+1)) .rend = none := by
  show (oddLadder k).δ _ _ = _
  unfold oddLadder
  simp

private theorem δ_zero_lend (k : Nat) (hk : 1 ≤ k) :
    (oddLadder k).δ (⟨0, by omega⟩ : Fin (2*k+1)) .lend =
      some (⟨0, by omega⟩, .lend, .R) := by
  show (oddLadder k).δ _ _ = _
  unfold oddLadder
  have h1 : ¬ ((0:Nat) = 2*k) := by omega
  simp [h1]


/-! ## One-step lemmas for the ladder -/

theorem read_work_head {q : Nat} (c : Config q) (a : Fin 2) (h : read c = .work a) :
    c.head ≠ 0 := by
  unfold read at h
  intro h0
  rw [if_pos h0] at h
  exact absurd h (by intro hc; cases hc)

theorem read_lend_head {q : Nat} (c : Config q) (h : read c = .lend) : c.head = 0 := by
  unfold read at h
  by_cases h0 : c.head = 0
  · exact h0
  · rw [if_neg h0] at h
    cases hg : c.tape[c.head - 1]? with
    | none => rw [hg] at h; simp at h
    | some a => rw [hg] at h; simp at h

theorem read_rend_head {q : Nat} (c : Config q) (h : read c = .rend) : 1 ≤ c.head := by
  unfold read at h
  by_cases h0 : c.head = 0
  · rw [if_pos h0] at h
    exact absurd h (by intro hc; cases hc)
  · rw [if_neg h0] at h
    cases hg : c.tape[c.head - 1]? with
    | some a => rw [hg] at h; simp at h
    | none =>
      have hle := List.getElem?_eq_none_iff.mp hg
      omega

/-- A step from a work cell, moving left. -/
theorem step_work_left {q : Nat} (M : Machine q) (s : Fin q) (h : Nat)
    (tp : List (Fin 2)) (a : Fin 2) (q' : Fin q) (w : Fin 2)
    (hread : read (⟨s, h, tp⟩ : Config q) = .work a)
    (hδ : M.δ s (.work a) = some (q', .work w, .L)) (h1 : 1 ≤ h) :
    step M (⟨s, h, tp⟩ : Config q) = some ⟨q', h - 1, tp.set (h - 1) w⟩ := by
  unfold step
  rw [hread, hδ]
  simp only []
  have h0 : ¬ ((⟨s, h, tp⟩ : Config q).head = 0) := by
    show ¬ (h = 0); omega
  simp only [h0, ↓reduceIte]

/-- A step from a work cell, moving right. -/
theorem step_work_right {q : Nat} (M : Machine q) (s : Fin q) (h : Nat)
    (tp : List (Fin 2)) (a : Fin 2) (q' : Fin q) (w : Fin 2)
    (hread : read (⟨s, h, tp⟩ : Config q) = .work a)
    (hδ : M.δ s (.work a) = some (q', .work w, .R)) (hle : h ≤ tp.length) :
    step M (⟨s, h, tp⟩ : Config q) = some ⟨q', h + 1, tp.set (h - 1) w⟩ := by
  unfold step
  rw [hread, hδ]
  simp only []
  simp only [hle, ↓reduceIte]

/-- A step from the right end marker, moving left. -/
theorem step_rend_left {q : Nat} (M : Machine q) (s : Fin q) (h : Nat)
    (tp : List (Fin 2)) (q' : Fin q)
    (hread : read (⟨s, h, tp⟩ : Config q) = .rend)
    (hδ : M.δ s .rend = some (q', .rend, .L)) :
    step M (⟨s, h, tp⟩ : Config q) = some ⟨q', h - 1, tp⟩ := by
  unfold step
  rw [hread, hδ]
  simp only []
  have h0 : ¬ ((⟨s, h, tp⟩ : Config q).head = 0) := by
    show ¬ (h = 0)
    have hh : 1 ≤ h := read_rend_head (⟨s, h, tp⟩ : Config q) hread
    omega
  simp only [h0, ↓reduceIte]

/-- A step from the left end marker, moving right. -/
theorem step_lend_right {q : Nat} (M : Machine q) (s : Fin q) (h : Nat)
    (tp : List (Fin 2)) (q' : Fin q)
    (hread : read (⟨s, h, tp⟩ : Config q) = .lend)
    (hδ : M.δ s .lend = some (q', .lend, .R)) :
    step M (⟨s, h, tp⟩ : Config q) = some ⟨q', h + 1, tp⟩ := by
  have h0 : h = 0 := read_lend_head _ hread
  unfold step
  rw [hread, hδ]
  simp only []
  simp only [show (⟨s, h, tp⟩ : Config q).head ≤ (⟨s, h, tp⟩ : Config q).tape.length from by
    show h ≤ tp.length; omega, ↓reduceIte]

theorem cfg_eq {q : Nat} {s s' : Fin q} {h h' : Nat} {t t' : List (Fin 2)}
    (hs : s = s') (hh : h = h') (ht : t = t') :
    (⟨s, h, t⟩ : Config q) = ⟨s', h', t'⟩ := by rw [hs, hh, ht]

/-- The sweep-step lemmas. -/
private theorem step_even_work (k L i h : Nat) (hi : i < 2*k) (hev : i % 2 = 0)
    (hh1 : 1 ≤ h) (hh2 : h ≤ L) (f : Fin L → Fin 2) :
    step (oddLadder k) (⟨⟨i, by omega⟩, h, toList f⟩ : Config (2*k+1)) =
      some ⟨⟨i, by omega⟩, h + 1, toList f⟩ := by
  have hread := read_toList_work (q := 2*k+1) (⟨i, by omega⟩ : Fin (2*k+1)) (h - 1) (by omega) f
  rw [show h - 1 + 1 = h by omega] at hread
  have hδ := δ_even_work k i hi hev (f ⟨h - 1, by omega⟩)
  have hstep := step_work_right (oddLadder k) ⟨i, by omega⟩ h (toList f)
    (f ⟨h - 1, by omega⟩) ⟨i, by omega⟩ (f ⟨h - 1, by omega⟩) hread hδ
    (by rw [toList_length]; exact hh2)
  rw [hstep, Option.some.injEq]
  exact cfg_eq rfl rfl (toList_set_self f ⟨h - 1, by omega⟩)

private theorem step_odd_work (k L i h : Nat) (hi : i < 2*k) (hodd : i % 2 = 1)
    (hh1 : 1 ≤ h) (hh2 : h ≤ L) (f : Fin L → Fin 2) :
    step (oddLadder k) (⟨⟨i, by omega⟩, h, toList f⟩ : Config (2*k+1)) =
      some ⟨⟨i, by omega⟩, h - 1, toList f⟩ := by
  have hread := read_toList_work (q := 2*k+1) (⟨i, by omega⟩ : Fin (2*k+1)) (h - 1) (by omega) f
  rw [show h - 1 + 1 = h by omega] at hread
  have hδ := δ_odd_work k i hi hodd (f ⟨h - 1, by omega⟩)
  have hstep := step_work_left (oddLadder k) ⟨i, by omega⟩ h (toList f)
    (f ⟨h - 1, by omega⟩) ⟨i, by omega⟩ (f ⟨h - 1, by omega⟩) hread hδ hh1
  rw [hstep, Option.some.injEq]
  exact cfg_eq rfl (by omega) (toList_set_self f ⟨h - 1, by omega⟩)

private theorem step_even_rend (k L i : Nat) (hi : i < 2*k) (hev : i % 2 = 0)
    (f : Fin L → Fin 2) :
    step (oddLadder k) (⟨⟨i, by omega⟩, L + 1, toList f⟩ : Config (2*k+1)) =
      some ⟨⟨i + 1, by omega⟩, L, toList f⟩ := by
  have hread := read_toList_rend (q := 2*k+1) (⟨i, by omega⟩ : Fin (2*k+1)) f
  have hδ := δ_even_rend k i hi hev
  have hstep := step_rend_left (oddLadder k) ⟨i, by omega⟩ (L + 1) (toList f)
    ⟨i + 1, by omega⟩ hread hδ
  rw [hstep, Option.some.injEq]
  exact cfg_eq rfl (by omega) rfl

private theorem step_odd_lend (k L i : Nat) (hi : i < 2*k) (hodd : i % 2 = 1)
    (f : Fin L → Fin 2) :
    step (oddLadder k) (⟨⟨i, by omega⟩, 0, toList f⟩ : Config (2*k+1)) =
      some ⟨⟨i + 1, by omega⟩, 1, toList f⟩ := by
  have hread := read_toList_lend (q := 2*k+1) (⟨i, by omega⟩ : Fin (2*k+1)) f
  have hδ := δ_odd_lend k i hi hodd
  have hstep := step_lend_right (oddLadder k) ⟨i, by omega⟩ 0 (toList f)
    ⟨i + 1, by omega⟩ hread hδ
  rw [hstep, Option.some.injEq]

private theorem step_zero_lend (k L : Nat) (hk : 1 ≤ k) (f : Fin L → Fin 2) :
    step (oddLadder k) (⟨⟨0, by omega⟩, 0, toList f⟩ : Config (2*k+1)) =
      some ⟨⟨0, by omega⟩, 1, toList f⟩ := by
  have hread := read_toList_lend (q := 2*k+1) (⟨0, by omega⟩ : Fin (2*k+1)) f
  have hδ := δ_zero_lend k hk
  have hstep := step_lend_right (oddLadder k) ⟨0, by omega⟩ 0 (toList f)
    ⟨0, by omega⟩ hread hδ
  rw [hstep, Option.some.injEq]

private theorem step_inc_one (k L j : Nat) (hj : j + 1 ≤ L) (f : Fin L → Fin 2)
    (hbit : (f ⟨j, by omega⟩).val = 1) :
    step (oddLadder k) (⟨⟨2*k, by omega⟩, j + 1, toList f⟩ : Config (2*k+1)) =
      some ⟨⟨2*k, by omega⟩, j + 2, toList (upd f ⟨j, by omega⟩ ⟨0, by decide⟩)⟩ := by
  have hread := read_toList_work (q := 2*k+1) (⟨2*k, by omega⟩ : Fin (2*k+1)) j (by omega) f
  rw [show j + 1 = j + 1 by rfl] at hread
  have hδ := δ_inc_one k (f ⟨j, by omega⟩) hbit
  have hstep := step_work_right (oddLadder k) ⟨2*k, by omega⟩ (j + 1) (toList f)
    (f ⟨j, by omega⟩) ⟨2*k, by omega⟩ ⟨0, by decide⟩ hread hδ
    (by rw [toList_length]; omega)
  rw [hstep, Option.some.injEq]
  refine cfg_eq rfl (by omega) ?_
  rw [show j + 1 - 1 = j by omega]
  exact toList_set f ⟨j, by omega⟩ ⟨0, by decide⟩

private theorem step_inc_zero (k L j : Nat) (hj : j + 1 ≤ L) (f : Fin L → Fin 2)
    (hbit : (f ⟨j, by omega⟩).val = 0) :
    step (oddLadder k) (⟨⟨2*k, by omega⟩, j + 1, toList f⟩ : Config (2*k+1)) =
      some ⟨⟨0, by omega⟩, j, toList (upd f ⟨j, by omega⟩ ⟨1, by decide⟩)⟩ := by
  have hread := read_toList_work (q := 2*k+1) (⟨2*k, by omega⟩ : Fin (2*k+1)) j (by omega) f
  have hδ := δ_inc_zero k (f ⟨j, by omega⟩) hbit
  have hstep := step_work_left (oddLadder k) ⟨2*k, by omega⟩ (j + 1) (toList f)
    (f ⟨j, by omega⟩) ⟨0, by omega⟩ ⟨1, by decide⟩ hread hδ (by omega)
  rw [hstep, Option.some.injEq]
  refine cfg_eq rfl (by omega) ?_
  rw [show j + 1 - 1 = j by omega]
  exact toList_set f ⟨j, by omega⟩ ⟨1, by decide⟩


/-! ## Runs of the ladder machine: sweeps, the counter, and halting -/

theorem run_one_eq {q : Nat} (M : Machine q) (c : Config q) :
    run M 1 c = step M c := by
  show (step M c).bind (run M 0) = step M c
  cases step M c with
  | none => rfl
  | some c' => rfl

theorem run_trans {q : Nat} (M : Machine q) {c c' c'' : Config q} {s t : Nat}
    (h1 : run M s c = some c') (h2 : run M t c' = some c'') :
    run M (s + t) c = some c'' := by
  rw [run_add, h1]
  simp only [Option.bind_some]
  exact h2

/-- Right sweep: an even sweep state `i < 2k`, `d` cells short of the right endmarker,
reaches the next state just left of the right endmarker in `d + 1` steps. -/
private theorem right_sweep (k L i d h : Nat) (hi : i < 2*k) (hev : i % 2 = 0)
    (hh1 : 1 ≤ h) (hd : h + d = L + 1) (f : Fin L → Fin 2) :
    run (oddLadder k) (d + 1) (⟨⟨i, by omega⟩, h, toList f⟩ : Config (2*k+1)) =
      some ⟨⟨i + 1, by omega⟩, L, toList f⟩ := by
  induction d generalizing h with
  | zero =>
    have hh : h = L + 1 := by omega
    subst hh
    rw [run_one_eq]
    exact step_even_rend k L i hi hev f
  | succ d ih =>
    have hle : h ≤ L := by omega
    rw [show d + 1 + 1 = 1 + (d + 1) by omega, run_add, run_one_eq]
    rw [step_even_work k L i h hi hev hh1 hle f]
    simp only [Option.bind_some]
    exact ih (h + 1) (by omega) (by omega)

/-- Left sweep: an odd sweep state `i < 2k` at cell `h` reaches the next state at cell 1
in `h + 1` steps. -/
private theorem left_sweep (k L i h : Nat) (hi : i < 2*k) (hodd : i % 2 = 1) (hh : h ≤ L)
    (f : Fin L → Fin 2) :
    run (oddLadder k) (h + 1) (⟨⟨i, by omega⟩, h, toList f⟩ : Config (2*k+1)) =
      some ⟨⟨i + 1, by omega⟩, 1, toList f⟩ := by
  induction h with
  | zero =>
    rw [run_one_eq]
    exact step_odd_lend k L i hi hodd f
  | succ h ih =>
    have hle : h ≤ L := by omega
    rw [show h + 1 + 1 = 1 + (h + 1) by omega, run_add, run_one_eq]
    rw [step_odd_work k L i (h + 1) hi hodd (by omega) (by omega) f]
    simp only [Option.bind_some]
    exact ih hle

/-- Two sweep states (right then left) cost `2(L+1)` steps and return to cell 1. -/
private theorem pair_step (k L j : Nat) (hj : j < k) (f : Fin L → Fin 2) :
    run (oddLadder k) (2*(L + 1))
        (⟨⟨2*j, by omega⟩, 1, toList f⟩ : Config (2*k+1)) =
      some ⟨⟨2*j + 2, by omega⟩, 1, toList f⟩ := by
  have hr := right_sweep k L (2*j) L 1 (by omega) (by omega) (by omega) (by omega) f
  have hl := left_sweep k L (2*j + 1) L (by omega) (by omega) (by omega) f
  have h := run_trans (oddLadder k) hr hl
  rw [show L + 1 + (L + 1) = 2*(L + 1) by omega] at h
  exact h

/-- The sweep chain: `m` sweep pairs take `2m(L+1)` steps. -/
private theorem chain (k L m j : Nat) (hj : j + m ≤ k) (f : Fin L → Fin 2) :
    run (oddLadder k) (2*m*(L + 1))
        (⟨⟨2*j, by omega⟩, 1, toList f⟩ : Config (2*k+1)) =
      some ⟨⟨2*(j + m), by omega⟩, 1, toList f⟩ := by
  induction m generalizing j with
  | zero =>
    have h0 : 2*0*(L + 1) = 0 := by omega
    rw [h0]
    have hc : (⟨⟨2*j, by omega⟩, 1, toList f⟩ : Config (2*k+1)) =
        ⟨⟨2*(j + 0), by omega⟩, 1, toList f⟩ :=
      cfg_eq (Fin.ext (by show 2 * j = 2 * (j + 0); omega)) rfl rfl
    rw [hc]
    rfl
  | succ m ih =>
    have hpair := pair_step k L j (by omega) f
    have hih := ih (j + 1) (by omega)
    have h := run_trans (oddLadder k) hpair hih
    have he : 2*(L + 1) + 2*m*(L + 1) = 2*(m + 1)*(L + 1) := by
      rw [← Nat.add_mul, show 2 + 2*m = 2*(m + 1) by omega]
    rw [he] at h
    have hc : (⟨⟨2*(j + (m + 1)), by omega⟩, 1, toList f⟩ : Config (2*k+1)) =
        ⟨⟨2*((j+1)+m), by omega⟩, 1, toList f⟩ :=
      cfg_eq (Fin.ext (by show 2 * (j + (m + 1)) = 2 * ((j + 1) + m); omega)) rfl rfl
    rw [hc]
    exact h

/-- State 0 at cell 1 reaches the increment state `2k` at cell 1 in `2k(L+1)` steps. -/
private theorem chain0 (k L : Nat) (hk : 1 ≤ k) (f : Fin L → Fin 2) :
    run (oddLadder k) ((2*k)*(L + 1))
        (⟨⟨0, by omega⟩, 1, toList f⟩ : Config (2*k+1)) =
      some ⟨⟨2*k, by omega⟩, 1, toList f⟩ := by
  have h := chain k L k 0 (by omega) f
  have h1 : (⟨⟨2*0, by omega⟩, 1, toList f⟩ : Config (2*k+1)) =
      ⟨⟨0, by omega⟩, 1, toList f⟩ :=
    cfg_eq (Fin.ext (by show 2 * 0 = 0; omega)) rfl rfl
  have h2 : (⟨⟨2*(0+k), by omega⟩, 1, toList f⟩ : Config (2*k+1)) =
      ⟨⟨2*k, by omega⟩, 1, toList f⟩ :=
    cfg_eq (Fin.ext (by show 2 * (0 + k) = 2 * k; omega)) rfl rfl
  rw [h1, h2] at h
  exact h

/-- The legal left-endmarker bounce of state `0`. -/
private theorem bounce0 (k L : Nat) (hk : 1 ≤ k) (f : Fin L → Fin 2) :
    run (oddLadder k) 1 (⟨⟨0, by omega⟩, 0, toList f⟩ : Config (2*k+1)) =
      some ⟨⟨0, by omega⟩, 1, toList f⟩ := by
  rw [run_one_eq]
  exact step_zero_lend k L hk f

/-- Right sweep from state 0 at any head `h ≤ L` (head 0 bounces through the left end
marker first): reaches state 1 at head `L` in `L + 2 - h` steps. -/
private theorem right_sweep_zero (k L h : Nat) (hk : 1 ≤ k) (hh : h ≤ L)
    (f : Fin L → Fin 2) :
    run (oddLadder k) (L + 2 - h) (⟨⟨0, by omega⟩, h, toList f⟩ : Config (2*k+1)) =
      some ⟨⟨1, by omega⟩, L, toList f⟩ := by
  by_cases h0 : h = 0
  · subst h0
    have hb := bounce0 k L hk f
    have hrs := right_sweep k L 0 L 1 (by omega) (by omega) (by omega)
      (by show 1 + L = L + 1; omega) f
    have h := run_trans (oddLadder k) hb hrs
    have he : 1 + (L + 1) = L + 2 - 0 := by omega
    rw [he] at h
    exact h
  · have hh1 : 1 ≤ h := by omega
    have hrs := right_sweep k L 0 (L + 1 - h) h (by omega) (by omega) hh1
      (by show h + (L + 1 - h) = L + 1; omega) f
    have he : L + 1 - h + 1 = L + 2 - h := by omega
    rwa [he] at hrs


/-- The carry phase of the increment state. -/
private theorem increment (k L j u t : Nat) (hjt : j + t < L) (ht : trailingOnes u = t) :
    run (oddLadder k) (t + 1)
        (⟨⟨2*k, by omega⟩, j + 1, toList (tapeShift L j u)⟩ : Config (2*k+1)) =
      some ⟨⟨0, by omega⟩, j + t, toList (tapeShift L j (u + 1))⟩ := by
  induction t generalizing j u with
  | zero =>
    have hu : u % 2 = 0 := trailingOnes_zero_mod u ht
    have hj : j < L := by omega
    have hcell : (tapeShift L j u ⟨j, hj⟩).val = 0 := by
      rw [tapeShift_cell hj, bitOf_zero_val]
      exact hu
    rw [run_one_eq, step_inc_zero k L j (by omega) (tapeShift L j u) hcell, Option.some.injEq]
    refine cfg_eq rfl ?_ ?_
    · omega
    · exact congrArg toList (tapeShift_update_even L j u hj hu)
  | succ t ih =>
    obtain ⟨hu, ht'⟩ := trailingOnes_succ u t ht
    have hj : j < L := by omega
    have hcell : (tapeShift L j u ⟨j, hj⟩).val = 1 := by
      rw [tapeShift_cell hj, bitOf_zero_val]
      exact hu
    have hstep := step_inc_one k L j (by omega) (tapeShift L j u) hcell
    have hfirst : run (oddLadder k) 1
        (⟨⟨2*k, by omega⟩, j + 1, toList (tapeShift L j u)⟩ : Config (2*k+1)) =
        some ⟨⟨2*k, by omega⟩, (j + 1) + 1, toList (tapeShift L (j + 1) (u / 2))⟩ := by
      rw [run_one_eq, hstep, Option.some.injEq]
      refine cfg_eq rfl ?_ ?_
      · omega
      · exact congrArg toList (tapeShift_update_odd L j u hj hu)
    have hih := ih (j + 1) (u / 2) (by omega) ht'
    have hcomb := run_trans (oddLadder k) hfirst hih
    rw [show 1 + (t + 1) = t + 1 + 1 by omega] at hcomb
    rw [hcomb, Option.some.injEq]
    refine cfg_eq rfl ?_ ?_
    · omega
    · exact congrArg toList (tapeShift_odd_tape L j u hu)


/-- The counter configuration: increment state `2k`, head at cell 1, tape encoding `v`. -/
private def Ccfg (k L v : Nat) : Config (2*k+1) :=
  ⟨⟨2*k, by omega⟩, 1, toList (enc L v)⟩

/-- A whole round: `v` increases by one in `(2k)(L+1) + 2` steps, for `v < 2^L - 1`. -/
private theorem round_step (k L v : Nat) (hk : 1 ≤ k) (hL : 1 ≤ L) (hv : v < 2^L - 1) :
    run (oddLadder k) ((2*k)*(L+1) + 2) (Ccfg k L v) = some (Ccfg k L (v + 1)) := by
  obtain ⟨t, ht⟩ : ∃ t, trailingOnes v = t := ⟨_, rfl⟩
  have htL : t < L := by
    have hge := trailingOnes_ge v
    rw [ht] at hge
    by_cases h : t < L
    · exact h
    · exfalso
      have h1 : 2^L ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have hinc := increment k L 0 v t (by omega) ht
  have hinc' : run (oddLadder k) (t + 1) (Ccfg k L v) =
      some ⟨⟨0, by omega⟩, t, toList (enc L (v + 1))⟩ := by
    have h1 : Ccfg k L v = (⟨⟨2*k, by omega⟩, 0 + 1, toList (tapeShift L 0 v)⟩ :
        Config (2*k+1)) := cfg_eq rfl rfl rfl
    rw [h1, hinc, Option.some.injEq]
    exact cfg_eq rfl (by omega) rfl
  have hrs := right_sweep_zero k L t hk (by omega) (enc L (v + 1))
  have hls := left_sweep k L 1 L (by omega) (by omega) (by omega) (enc L (v + 1))
  have hch := chain k L (k - 1) 1 (by omega) (enc L (v + 1))
  have h1 := run_trans (oddLadder k) hinc' hrs
  have h2 := run_trans (oddLadder k) h1 hls
  have h3 := run_trans (oddLadder k) h2 hch
  have hlen : (t + 1) + (L + 2 - t) + (L + 1) + 2*(k - 1)*(L + 1)
      = (2*k)*(L+1) + 2 := by
    have hk1 : 2 + 2*(k-1) = 2*k := by omega
    have ht1 : (t + 1) + (L + 2 - t) = L + 3 := by omega
    have hpoly : (L + 3) + (L + 1) + 2*(k - 1)*(L + 1)
        = (2 + 2*(k-1)) * (L + 1) + 2 := by
      rw [Nat.add_mul]
      omega
    rw [ht1, hpoly, hk1]
  rw [hlen] at h3
  rw [h3, Option.some.injEq]
  exact cfg_eq (Fin.ext (by show 2 * (1 + (k - 1)) = 2 * k; omega)) rfl rfl

/-- Iteration: `v` rounds take `v*((2k)(L+1) + 2)` steps. -/
private theorem iterate (k L v : Nat) (hk : 1 ≤ k) (hL : 1 ≤ L) (hv : v ≤ 2^L - 1) :
    run (oddLadder k) (v * ((2*k)*(L+1) + 2)) (Ccfg k L 0) = some (Ccfg k L v) := by
  induction v with
  | zero =>
    have h0 : 0 * ((2*k)*(L+1) + 2) = 0 := by omega
    rw [h0]
    rfl
  | succ v ih =>
    have hp := ih (by omega)
    have hs := round_step k L v hk hL (by omega)
    have h := run_trans (oddLadder k) hp hs
    have hm : v * ((2*k)*(L+1) + 2) + ((2*k)*(L+1) + 2)
        = (v + 1) * ((2*k)*(L+1) + 2) := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hm] at h
    exact h

/-- Overflow: from the increment state with `d` ones left, the machine clears them and
reaches the right end marker in `d` steps. -/
private theorem overflow (k L j d : Nat) (hjd : j + d = L) :
    run (oddLadder k) d
        (⟨⟨2*k, by omega⟩, j + 1, toList (tapeShift L j (2^d - 1))⟩ : Config (2*k+1)) =
      some ⟨⟨2*k, by omega⟩, L + 1, toList (fun _ : Fin L => (0 : Fin 2))⟩ := by
  induction d generalizing j with
  | zero =>
    have hj : j = L := by omega
    rw [hj]
    have ht : tapeShift L L (2^0 - 1) = (fun _ : Fin L => (0 : Fin 2)) := by
      have hz : (2:Nat)^0 - 1 = 0 := rfl
      rw [hz]
      exact tapeShift_all_zero (Nat.le_refl L)
    rw [ht]
    rfl
  | succ d ih =>
    have hjL : j < L := by omega
    have hbit : (tapeShift L j (2^(d+1) - 1) ⟨j, hjL⟩).val = 1 := by
      rw [tapeShift_cell hjL, bitOf_zero_val]
      have h2 : 2^(d+1) = 2^d * 2 := Nat.pow_succ 2 d
      have hpos : 1 ≤ 2^d := Nat.two_pow_pos d
      omega
    have hodd : (2^(d+1) - 1) % 2 = 1 := by
      have h2 : 2^(d+1) = 2^d * 2 := Nat.pow_succ 2 d
      have hpos : 1 ≤ 2^d := Nat.two_pow_pos d
      omega
    have hdiv : (2^(d+1) - 1) / 2 = 2^d - 1 := by
      have h := div_two_pow_sub_one (d+1) 1 (by omega)
      simpa using h
    have hstep := step_inc_one k L j (by omega) (tapeShift L j (2^(d+1) - 1)) hbit
    have hfirst : run (oddLadder k) 1
        (⟨⟨2*k, by omega⟩, j + 1, toList (tapeShift L j (2^(d+1) - 1))⟩ : Config (2*k+1)) =
        some (⟨⟨2*k, by omega⟩, (j + 1) + 1, toList (tapeShift L (j + 1) (2^d - 1))⟩ :
          Config (2*k+1)) := by
      rw [run_one_eq, hstep, Option.some.injEq]
      refine cfg_eq rfl (by omega) ?_
      have hupd := tapeShift_update_odd L j (2^(d+1) - 1) hjL hodd
      rw [hdiv] at hupd
      exact congrArg toList hupd
    have hih := ih (j + 1) (by omega)
    have h := run_trans (oddLadder k) hfirst hih
    rwa [show 1 + d = d + 1 by omega] at h


private theorem toList_zero {L : Nat} :
    toList (fun _ : Fin L => (0 : Fin 2)) = List.replicate L (0 : Fin 2) := by
  apply List.ext_getElem
  · rw [toList_length, List.length_replicate]
  · intro i hi1 hi2
    rw [toList_getElem (fun _ : Fin L => (0 : Fin 2)) i (by rw [toList_length] at hi1; exact hi1)]
    rw [List.getElem_replicate]

/-- **The sweep-ladder lower bound.** For `k ≥ 1` the `(2k+1)`-state machine `oddLadder k`
halts from the blank tape of length `2k+1` after
`((2k)(2k+2) + 2)·2^(2k+1) + (2k+1) − 2 = (n² + 1)·2^n + n − 2` steps, `n = 2k+1`. -/
theorem oddLadder_halts (k : Nat) (hk : 1 ≤ k) :
    HaltsAt (oddLadder k) (bbStart (2*k+1) (by omega))
      (((2*k)*((2*k+1)+1) + 2) * 2^(2*k+1) + (2*k+1) - 2) := by
  have hL : 1 ≤ 2*k+1 := by omega
  -- the three phases, with `L = 2k+1`
  have hc0 := chain0 k (2*k+1) hk (enc (2*k+1) 0)
  have hit := iterate k (2*k+1) (2^(2*k+1) - 1) hk hL (Nat.le_refl _)
  have hov := overflow k (2*k+1) 0 (2*k+1) (by omega)
  have ha := run_trans (oddLadder k) hc0 hit
  have hb := run_trans (oddLadder k) ha hov
  -- the total time
  have hlen : (2*k)*((2*k+1)+1) + (2^(2*k+1) - 1) * ((2*k)*((2*k+1)+1) + 2) + (2*k+1)
      = ((2*k)*((2*k+1)+1) + 2) * 2^(2*k+1) + (2*k+1) - 2 := by
    have hsub1 : (2^(2*k+1) - 1) * ((2*k)*((2*k+1)+1) + 2)
        = 2^(2*k+1) * ((2*k)*((2*k+1)+1) + 2) - ((2*k)*((2*k+1)+1) + 2) := by
      rw [Nat.sub_mul, Nat.one_mul]
    have hpos : 2^(2*k+1) * ((2*k)*((2*k+1)+1) + 2) ≥ (2*k)*((2*k+1)+1) + 2 := by
      have h1 : 1 ≤ 2^(2*k+1) := Nat.two_pow_pos (2*k+1)
      calc (2*k)*((2*k+1)+1) + 2 = 1 * ((2*k)*((2*k+1)+1) + 2) := by rw [Nat.one_mul]
        _ ≤ 2^(2*k+1) * ((2*k)*((2*k+1)+1) + 2) :=
          Nat.mul_le_mul h1 (Nat.le_refl _)
    rw [hsub1]
    rw [Nat.mul_comm ((2*k)*((2*k+1)+1) + 2) (2^(2*k+1))]
    omega
  rw [hlen] at hb
  -- the initial configuration
  have hinit : bbStart (2*k+1) (by omega) =
      (⟨⟨0, by omega⟩, 1, toList (enc (2*k+1) 0)⟩ : Config (2*k+1)) := by
    rw [enc_zero]
    refine cfg_eq rfl rfl ?_
    apply List.ext_getElem
    · rw [toList_length, List.length_replicate]
    · intro i hi1 hi2
      rw [toList_getElem (fun _ : Fin (2*k+1) => (⟨0, by decide⟩ : Fin 2)) i
        (by rw [List.length_replicate] at hi1; exact hi1)]
      rw [List.getElem_replicate]
      rfl
  rw [hinit]
  refine ⟨⟨⟨2*k, by omega⟩, 2*k+1 + 1, toList (fun _ : Fin (2*k+1) => (0 : Fin 2))⟩, hb, ?_⟩
  -- halting: the head is on the right endmarker in the increment state
  show step (oddLadder k)
    ⟨⟨2*k, by omega⟩, 2*k+1 + 1, toList (fun _ : Fin (2*k+1) => (0 : Fin 2))⟩ = none
  unfold step
  rw [read_toList_rend (q := 2*k+1) (⟨2*k, by omega⟩ : Fin (2*k+1))
    (fun _ : Fin (2*k+1) => (0 : Fin 2)), δ_inc_rend]


/-- **The sweep-ladder runtime at an arbitrary tape length `L`**: the `(2k+1)`-state ladder
machine halts from the blank tape of length `L` after `((2k)(L+1)+2)·2^L + L − 2` steps. -/
theorem oddLadder_halts_L (k L : Nat) (hk : 1 ≤ k) (hL : 1 ≤ L) :
    HaltsAt (oddLadder k) (bbStartL (2*k+1) L (by omega))
      (((2*k)*(L+1) + 2) * 2^L + L - 2) := by
  have hc0 := chain0 k L hk (enc L 0)
  have hit := iterate k L (2^L - 1) hk hL (Nat.le_refl _)
  have hov := overflow k L 0 L (by omega)
  have ha := run_trans (oddLadder k) hc0 hit
  have hb := run_trans (oddLadder k) ha hov
  have hlen : (2*k)*(L+1) + (2^L - 1) * ((2*k)*(L+1) + 2) + L
      = ((2*k)*(L+1) + 2) * 2^L + L - 2 := by
    have hsub1 : (2^L - 1) * ((2*k)*(L+1) + 2)
        = 2^L * ((2*k)*(L+1) + 2) - ((2*k)*(L+1) + 2) := by
      rw [Nat.sub_mul, Nat.one_mul]
    have hpos : 2^L * ((2*k)*(L+1) + 2) ≥ (2*k)*(L+1) + 2 := by
      have h1 : 1 ≤ 2^L := Nat.two_pow_pos L
      calc (2*k)*(L+1) + 2 = 1 * ((2*k)*(L+1) + 2) := by rw [Nat.one_mul]
        _ ≤ 2^L * ((2*k)*(L+1) + 2) := Nat.mul_le_mul h1 (Nat.le_refl _)
    rw [hsub1]
    rw [Nat.mul_comm ((2*k)*(L+1) + 2) (2^L)]
    omega
  rw [hlen] at hb
  have hinit : bbStartL (2*k+1) L (by omega) =
      (⟨⟨0, by omega⟩, 1, toList (enc L 0)⟩ : Config (2*k+1)) := by
    rw [enc_zero]
    refine cfg_eq rfl rfl ?_
    apply List.ext_getElem
    · rw [toList_length, List.length_replicate]
    · intro i hi1 hi2
      rw [toList_getElem (fun _ : Fin L => (⟨0, by decide⟩ : Fin 2)) i
        (by rw [List.length_replicate] at hi1; exact hi1)]
      rw [List.getElem_replicate]
      rfl
  rw [hinit]
  refine ⟨⟨⟨2*k, by omega⟩, L + 1, toList (fun _ : Fin L => (0 : Fin 2))⟩, hb, ?_⟩
  show step (oddLadder k)
    ⟨⟨2*k, by omega⟩, L + 1, toList (fun _ : Fin L => (0 : Fin 2))⟩ = none
  unfold step
  rw [read_toList_rend (q := 2*k+1) (⟨2*k, by omega⟩ : Fin (2*k+1))
    (fun _ : Fin L => (0 : Fin 2)), δ_inc_rend]

end DLBAParity.Solved
