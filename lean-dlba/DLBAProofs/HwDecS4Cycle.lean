import DLBAProofs.HwDecS6Exh

/-!
# HwDec4 cycle: one full count-down of an `n`-bit counter, one erased `1` of the `R` block per tick.

Tape layout (left to right): `X` (ends with the separator `0`), the `R` block `1^r`, a gap `0^z`,
a fence `1`, the counter `encL n v` (least significant bit first), then the right end marker.
-/
namespace DLBAParity.HwDec4
open List

/-- The tick core: walk left over `1^(t+1)` (counter prefix + fence) and the gap, erase the last
`1` of the `R` block, stop one cell further left in state `U3`. -/
theorem tick_core {q : Nat} (M : Machine q) {U1 U2 U3 : Fin q}
    (u1a : M.δ U1 (.work 1) = some (U1, .work 1, .L))
    (u1b : M.δ U1 (.work 0) = some (U2, .work 0, .L))
    (u2a : M.δ U2 (.work 0) = some (U2, .work 0, .L))
    (u2b : M.δ U2 (.work 1) = some (U3, .work 0, .L))
    (X S : List (Fin 2)) (r z t : Nat) :
    Reach M ⟨U1, X.length + (r + 1) + (z + 1) + t + 1,
        X ++ replicate (r + 1) 1 ++ replicate (z + 1) 0 ++ replicate (t + 1) 1 ++ S⟩
      ⟨U3, X.length + r, X ++ replicate r 1 ++ replicate (z + 2) 0 ++ replicate (t + 1) 1 ++ S⟩ := by
  -- walk left over the ones block
  have h1 := walkL M u1a (t + 1) (X ++ replicate (r + 1) 1 ++ replicate (z + 1) 0) S
  have h1' := Reach.cast h1 (g := X.length + (r + 1) + (z + 1) + t + 1)
    (U := X ++ replicate (r + 1) 1 ++ replicate (z + 1) 0 ++ replicate (t + 1) 1 ++ S)
    (g' := X.length + r + 1 + z + 1)
    (U' := X ++ replicate (r + 1) 1 ++ replicate (z + 1) 0 ++ replicate (t + 1) 1 ++ S)
    (by simp; try omega) (by simp) (by simp; try omega) (by simp)
  -- step onto the gap
  have h2 := stepL M (X ++ replicate (r + 1) 1 ++ replicate z 0) (replicate (t + 1) 1 ++ S) u1b
  have e2 : (X ++ replicate (r + 1) 1 ++ replicate z 0 ++ 0 :: (replicate (t + 1) 1 ++ S))
      = X ++ replicate (r + 1) 1 ++ replicate (z + 1) 0 ++ replicate (t + 1) 1 ++ S := by
    simp [replicate_succ']
  have e2b : (X ++ replicate (r + 1) 1 ++ replicate z 0).length + 1 = X.length + r + 1 + z + 1 := by
    simp; omega
  have e2c : (X ++ replicate (r + 1) 1 ++ replicate z 0).length = X.length + (r + 1) + z := by simp; try omega
  rw [e2, e2b, e2c] at h2
  -- walk left over the gap
  have h3 := walkL M u2a z (X ++ replicate (r + 1) 1) (0 :: replicate (t + 1) 1 ++ S)
  have h3' := Reach.cast h3 (g := X.length + (r + 1) + z)
    (U := X ++ replicate (r + 1) 1 ++ replicate (z + 1) 0 ++ replicate (t + 1) 1 ++ S)
    (g' := X.length + r + 1)
    (U' := X ++ replicate (r + 1) 1 ++ replicate (z + 1) 0 ++ replicate (t + 1) 1 ++ S)
    (by simp) (by simp [replicate_succ']) (by simp; try omega) (by simp [replicate_succ'])
  -- erase the last one of the R block
  have h4 := stepL M (X ++ replicate r 1) (replicate (z + 1) 0 ++ replicate (t + 1) 1 ++ S) u2b
  have e4 : X ++ replicate r 1 ++ 1 :: (replicate (z + 1) 0 ++ replicate (t + 1) 1 ++ S)
      = X ++ replicate (r + 1) 1 ++ replicate (z + 1) 0 ++ replicate (t + 1) 1 ++ S := by
    simp [replicate_succ']
  have e4b : X ++ replicate r 1 ++ 0 :: (replicate (z + 1) 0 ++ replicate (t + 1) 1 ++ S)
      = X ++ replicate r 1 ++ replicate (z + 2) 0 ++ replicate (t + 1) 1 ++ S := by
    simp [replicate_succ]
  have e4c : (X ++ replicate r 1).length + 1 = X.length + r + 1 := by simp; try omega
  have e4d : (X ++ replicate r 1).length = X.length + r := by simp; try omega
  rw [e4, e4b, e4c, e4d] at h4
  exact h1'.trans (Reach.step_trans h2 (h3'.trans (Reach.of_step h4)))

/-- After the tick core with a non-empty `R` block left: walk back right to the counter. -/
theorem tick_back {q : Nat} (M : Machine q) {U3 U4 D : Fin q}
    (u3a : M.δ U3 (.work 1) = some (U4, .work 1, .R))
    (u4a : M.δ U4 (.work 0) = some (U4, .work 0, .R))
    (u4b : M.δ U4 (.work 1) = some (D, .work 1, .R))
    (X S : List (Fin 2)) (r z t : Nat) :
    Reach M ⟨U3, X.length + (r + 1), X ++ replicate (r + 1) 1 ++ replicate (z + 2) 0 ++ replicate (t + 1) 1 ++ S⟩
      ⟨D, X.length + (r + 1) + (z + 2) + 2,
        X ++ replicate (r + 1) 1 ++ replicate (z + 2) 0 ++ replicate (t + 1) 1 ++ S⟩ := by
  have h1 := stepR M (X ++ replicate r 1) (replicate (z + 2) 0 ++ replicate (t + 1) 1 ++ S) u3a
  have e1 : X ++ replicate r 1 ++ 1 :: (replicate (z + 2) 0 ++ replicate (t + 1) 1 ++ S)
      = X ++ replicate (r + 1) 1 ++ replicate (z + 2) 0 ++ replicate (t + 1) 1 ++ S := by
    simp [replicate_succ']
  have e1b : (X ++ replicate r 1).length + 1 = X.length + (r + 1) := by simp; try omega
  have e1c : (X ++ replicate r 1).length + 2 = X.length + (r + 1) + 1 := by simp; try omega
  rw [e1, e1b, e1c] at h1
  have h2 := walkR M u4a (z + 2) (X ++ replicate (r + 1) 1) (replicate (t + 1) 1 ++ S)
  have h2' := Reach.cast h2 (g := X.length + (r + 1) + 1)
    (U := X ++ replicate (r + 1) 1 ++ replicate (z + 2) 0 ++ replicate (t + 1) 1 ++ S)
    (g' := X.length + (r + 1) + (z + 2) + 1)
    (U' := X ++ replicate (r + 1) 1 ++ replicate (z + 2) 0 ++ replicate (t + 1) 1 ++ S)
    (by simp) (by simp) (by simp; try omega) (by simp)
  have h3 := stepR M (X ++ replicate (r + 1) 1 ++ replicate (z + 2) 0) (replicate t 1 ++ S) u4b
  have e3 : X ++ replicate (r + 1) 1 ++ replicate (z + 2) 0 ++ 1 :: (replicate t 1 ++ S)
      = X ++ replicate (r + 1) 1 ++ replicate (z + 2) 0 ++ replicate (t + 1) 1 ++ S := by
    simp [replicate_succ]
  have e3b : (X ++ replicate (r + 1) 1 ++ replicate (z + 2) 0).length + 1
      = X.length + (r + 1) + (z + 2) + 1 := by simp; try omega
  have e3c : (X ++ replicate (r + 1) 1 ++ replicate (z + 2) 0).length + 2
      = X.length + (r + 1) + (z + 2) + 2 := by simp; try omega
  rw [e3, e3b, e3c] at h3
  exact Reach.step_trans h1 (h2'.trans (Reach.of_step h3))

/-- The counter fragment of the machine: count-down state `D`, tick states `U1…U4`, final tick
states `V1…V3`, exit `E` (success), `F` (the `R` block ran out). -/
structure CycSpec {q : Nat} (M : Machine q) (D U1 U2 U3 U4 V1 V2 V3 E F : Fin q) : Prop where
  d0 : M.δ D (.work 0) = some (D, .work 1, .R)
  d1 : M.δ D (.work 1) = some (U1, .work 0, .L)
  dr : M.δ D .rend = some (V1, .rend, .L)
  u1a : M.δ U1 (.work 1) = some (U1, .work 1, .L)
  u1b : M.δ U1 (.work 0) = some (U2, .work 0, .L)
  u2a : M.δ U2 (.work 0) = some (U2, .work 0, .L)
  u2b : M.δ U2 (.work 1) = some (U3, .work 0, .L)
  u3a : M.δ U3 (.work 1) = some (U4, .work 1, .R)
  u3b : M.δ U3 (.work 0) = some (F, .work 0, .L)
  u4a : M.δ U4 (.work 0) = some (U4, .work 0, .R)
  u4b : M.δ U4 (.work 1) = some (D, .work 1, .R)
  v1a : M.δ V1 (.work 1) = some (V1, .work 1, .L)
  v1b : M.δ V1 (.work 0) = some (V2, .work 0, .L)
  v2a : M.δ V2 (.work 0) = some (V2, .work 0, .L)
  v2b : M.δ V2 (.work 1) = some (V3, .work 0, .L)
  v3a : M.δ V3 (.work 1) = some (E, .work 1, .R)
  v3b : M.δ V3 (.work 0) = some (F, .work 0, .L)

/-- The tape of the counter phase. -/
def ctape (X : List (Fin 2)) (r z : Nat) (C : List (Fin 2)) : List (Fin 2) :=
  X ++ replicate r 1 ++ replicate z 0 ++ 1 :: C

theorem ctape_length (X : List (Fin 2)) (r z : Nat) (C : List (Fin 2)) :
    (ctape X r z C).length = X.length + r + z + 1 + C.length := by
  simp [ctape]; omega

/-- **The cycle.** From the least significant counter cell with value `v` and `r ≥ v + 2`, the
machine performs `v + 1` ticks (`v` count-down ticks and the final one), refills the counter to
`2^n - 1` (all ones), and stops in `E` on the cell just erased. -/
theorem cycle_ok {q : Nat} {M : Machine q} {D U1 U2 U3 U4 V1 V2 V3 E F : Fin q}
    (hs : CycSpec M D U1 U2 U3 U4 V1 V2 V3 E F) (n : Nat) :
    ∀ v, v < 2 ^ n → ∀ (X : List (Fin 2)) (r z : Nat), v + 2 ≤ r → 1 ≤ z →
      Reach M ⟨D, X.length + r + z + 2, ctape X r z (encL n v)⟩
        ⟨E, X.length + r - v, ctape X (r - v - 1) (z + v + 1) (replicate n 1)⟩ := by
  intro v
  induction v with
  | zero =>
    intro _ X r z hr hz
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    rw [encL_zero]
    -- count-down over n zeros, writing ones
    have h1 := walkR M hs.d0 n (X ++ replicate (r' + 2) 1 ++ replicate (z' + 1) 0 ++ [1]) []
    have h1' := Reach.cast h1 (g := X.length + (r' + 2) + (z' + 1) + 2)
      (U := ctape X (r' + 2) (z' + 1) (replicate n 0))
      (g' := X.length + (r' + 2) + (z' + 1) + 1 + n + 1)
      (U' := ctape X (r' + 2) (z' + 1) (replicate n 1))
      (by simp; try omega) (by simp [ctape]) (by simp; try omega) (by simp [ctape])
    have hlen : (ctape X (r' + 2) (z' + 1) (replicate n 1)).length
        = X.length + (r' + 2) + (z' + 1) + 1 + n := by rw [ctape_length]; simp
    have h2 := stepRend M (ctape X (r' + 2) (z' + 1) (replicate n 1)) hs.dr
    rw [hlen] at h2
    have h3 := tick_core M hs.v1a hs.v1b hs.v2a hs.v2b X [] (r' + 1) z' n
    have h3' := Reach.cast h3 (g := X.length + (r' + 2) + (z' + 1) + 1 + n)
      (U := ctape X (r' + 2) (z' + 1) (replicate n 1))
      (g' := X.length + (r' + 1)) (U' := X ++ replicate (r' + 1) 1 ++ replicate (z' + 2) 0 ++
        replicate (n + 1) 1 ++ [])
      (by omega) (by simp [ctape, replicate_succ]) rfl rfl
    have h4 := stepR M (X ++ replicate r' 1) (replicate (z' + 2) 0 ++ replicate (n + 1) 1 ++ []) hs.v3a
    have e4 : X ++ replicate r' 1 ++ 1 :: (replicate (z' + 2) 0 ++ replicate (n + 1) 1 ++ [])
        = X ++ replicate (r' + 1) 1 ++ replicate (z' + 2) 0 ++ replicate (n + 1) 1 ++ [] := by
      simp [replicate_succ']
    have e4b : (X ++ replicate r' 1).length + 1 = X.length + (r' + 1) := by simp; try omega
    rw [e4, e4b] at h4
    have hfin : Reach M ⟨D, X.length + (r' + 2) + (z' + 1) + 2, ctape X (r' + 2) (z' + 1) (replicate n 0)⟩
        ⟨E, (X ++ replicate r' 1).length + 2,
          X ++ replicate (r' + 1) 1 ++ replicate (z' + 2) 0 ++ replicate (n + 1) 1 ++ []⟩ :=
      h1'.trans (Reach.step_trans h2 (h3'.trans (Reach.of_step h4)))
    refine Reach.cast hfin rfl rfl ?_ ?_
    · simp; omega
    · simp [ctape, replicate_succ]
  | succ v ih =>
    intro hv X r z hr hz
    obtain ⟨p, t, hp1, hp2⟩ := encL_dec n v hv
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 3 := ⟨r - 3, by omega⟩
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    rw [hp1]
    -- count-down over t zeros
    have h1 := walkR M hs.d0 t (X ++ replicate (r' + 3) 1 ++ replicate (z' + 1) 0 ++ [1]) (1 :: p)
    have h1' := Reach.cast h1 (g := X.length + (r' + 3) + (z' + 1) + 2)
      (U := ctape X (r' + 3) (z' + 1) (replicate t 0 ++ 1 :: p))
      (g' := X.length + (r' + 3) + (z' + 1) + 1 + t + 1)
      (U' := ctape X (r' + 3) (z' + 1) (replicate t 1 ++ 1 :: p))
      (by simp; try omega) (by simp [ctape]) (by simp; try omega) (by simp [ctape])
    -- borrow: write 0, turn left
    have h2 := stepL M (X ++ replicate (r' + 3) 1 ++ replicate (z' + 1) 0 ++ 1 :: replicate t 1) p hs.d1
    have e2 : X ++ replicate (r' + 3) 1 ++ replicate (z' + 1) 0 ++ 1 :: replicate t 1 ++ 1 :: p
        = ctape X (r' + 3) (z' + 1) (replicate t 1 ++ 1 :: p) := by simp [ctape]
    have e2b : (X ++ replicate (r' + 3) 1 ++ replicate (z' + 1) 0 ++ 1 :: replicate t 1).length + 1
        = X.length + (r' + 3) + (z' + 1) + 1 + t + 1 := by simp; try omega
    rw [e2, e2b] at h2
    -- tick
    have h3 := tick_core M hs.u1a hs.u1b hs.u2a hs.u2b X (0 :: p) (r' + 2) z' t
    have h3' := Reach.cast h3 (g := (X ++ replicate (r' + 3) 1 ++ replicate (z' + 1) 0 ++
        1 :: replicate t 1).length)
      (U := X ++ replicate (r' + 3) 1 ++ replicate (z' + 1) 0 ++ 1 :: replicate t 1 ++ 0 :: p)
      (g' := X.length + (r' + 2))
      (U' := X ++ replicate (r' + 2) 1 ++ replicate (z' + 2) 0 ++ replicate (t + 1) 1 ++ 0 :: p)
      (by simp; try omega) (by simp [replicate_succ]) rfl rfl
    have h4 := tick_back M hs.u3a hs.u4a hs.u4b X (0 :: p) (r' + 1) z' t
    have h5 := ih (by omega) X (r' + 2) (z' + 2) (by omega) (by omega)
    rw [hp2] at h5
    have h5' := Reach.cast h5 (g := X.length + (r' + 1 + 1) + (z' + 2) + 2)
      (U := X ++ replicate (r' + 1 + 1) 1 ++ replicate (z' + 2) 0 ++ replicate (t + 1) 1 ++ 0 :: p)
      (g' := X.length + (r' + 3) - (v + 1))
      (U' := ctape X (r' + 3 - (v + 1) - 1) (z' + 1 + (v + 1) + 1) (replicate n 1))
      (by omega) (by simp [ctape, replicate_succ]) (by omega)
      (by
        have a : r' + 1 + 1 - v - 1 = r' + 3 - (v + 1) - 1 := by omega
        have b : z' + 2 + v + 1 = z' + 1 + (v + 1) + 1 := by omega
        rw [a, b])
    exact h1'.trans (Reach.step_trans h2 (h3'.trans (h4.trans h5')))


/-- The `R` block ran out at a tick: the machine is in `F` on a cell of the tape (same length). -/
theorem cycle_fail {q : Nat} {M : Machine q} {D U1 U2 U3 U4 V1 V2 V3 E F : Fin q}
    (hs : CycSpec M D U1 U2 U3 U4 V1 V2 V3 E F) (n : Nat) :
    ∀ v, v < 2 ^ n → ∀ (Y : List (Fin 2)) (r z : Nat), 1 ≤ r → r ≤ v + 1 → 1 ≤ z →
      ∃ h T, Reach M ⟨D, (Y ++ [0]).length + r + z + 2, ctape (Y ++ [0]) r z (encL n v)⟩ ⟨F, h, T⟩ ∧
        h ≤ T.length ∧ T.length = (ctape (Y ++ [0]) r z (encL n v)).length := by
  intro v
  induction v with
  | zero =>
    intro _ Y r z hr1 hr hz
    obtain rfl : r = 1 := by omega
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    rw [encL_zero]
    have h1 := walkR M hs.d0 n ((Y ++ [0]) ++ replicate 1 1 ++ replicate (z' + 1) 0 ++ [1]) []
    have h1' := Reach.cast h1 (g := (Y ++ [0]).length + 1 + (z' + 1) + 2)
      (U := ctape (Y ++ [0]) 1 (z' + 1) (replicate n 0))
      (g' := (ctape (Y ++ [0]) 1 (z' + 1) (replicate n 1)).length + 1)
      (U' := ctape (Y ++ [0]) 1 (z' + 1) (replicate n 1))
      (by simp; try omega) (by simp [ctape]) (by simp [ctape]; try omega) (by simp [ctape])
    have h2 := stepRend M (ctape (Y ++ [0]) 1 (z' + 1) (replicate n 1)) hs.dr
    have h3 := tick_core M hs.v1a hs.v1b hs.v2a hs.v2b (Y ++ [0]) [] 0 z' n
    have h3' := Reach.cast h3 (g := (ctape (Y ++ [0]) 1 (z' + 1) (replicate n 1)).length)
      (U := ctape (Y ++ [0]) 1 (z' + 1) (replicate n 1))
      (g' := Y.length + 1) (U' := Y ++ 0 :: (replicate (z' + 2) 0 ++ replicate (n + 1) 1))
      (by simp [ctape]; try omega) (by simp [ctape, replicate_succ]) (by simp) (by simp)
    have h4 := stepL M Y (replicate (z' + 2) 0 ++ replicate (n + 1) 1) hs.v3b
    refine ⟨Y.length, Y ++ 0 :: (replicate (z' + 2) 0 ++ replicate (n + 1) 1),
      h1'.trans (Reach.step_trans h2 (h3'.trans (Reach.of_step h4))), by simp, ?_⟩
    simp [ctape]; try omega
  | succ v ih =>
    intro hv Y r z hr1 hr hz
    obtain ⟨p, t, hp1, hp2⟩ := encL_dec n v hv
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [hp1]
    have h1 := walkR M hs.d0 t ((Y ++ [0]) ++ replicate (r' + 1) 1 ++ replicate (z' + 1) 0 ++ [1]) (1 :: p)
    have h1' := Reach.cast h1 (g := (Y ++ [0]).length + (r' + 1) + (z' + 1) + 2)
      (U := ctape (Y ++ [0]) (r' + 1) (z' + 1) (replicate t 0 ++ 1 :: p))
      (g' := ((Y ++ [0]) ++ replicate (r' + 1) 1 ++ replicate (z' + 1) 0 ++ 1 :: replicate t 1).length + 1)
      (U' := ((Y ++ [0]) ++ replicate (r' + 1) 1 ++ replicate (z' + 1) 0 ++ 1 :: replicate t 1) ++ 1 :: p)
      (by simp; try omega) (by simp [ctape]) (by simp; try omega) (by simp)
    have h2 := stepL M ((Y ++ [0]) ++ replicate (r' + 1) 1 ++ replicate (z' + 1) 0 ++ 1 :: replicate t 1) p hs.d1
    have h3 := tick_core M hs.u1a hs.u1b hs.u2a hs.u2b (Y ++ [0]) (0 :: p) r' z' t
    have h3' := Reach.cast h3 (g := ((Y ++ [0]) ++ replicate (r' + 1) 1 ++ replicate (z' + 1) 0 ++
        1 :: replicate t 1).length)
      (U := (Y ++ [0]) ++ replicate (r' + 1) 1 ++ replicate (z' + 1) 0 ++ 1 :: replicate t 1 ++ 0 :: p)
      (g' := (Y ++ [0]).length + r')
      (U' := (Y ++ [0]) ++ replicate r' 1 ++ replicate (z' + 2) 0 ++ replicate (t + 1) 1 ++ 0 :: p)
      (by simp; try omega) (by simp [replicate_succ]) rfl rfl
    have hpre := h1'.trans (Reach.step_trans h2 h3')
    have hlen : ((Y ++ [0]) ++ replicate r' 1 ++ replicate (z' + 2) 0 ++ replicate (t + 1) 1 ++ 0 :: p).length
        = (ctape (Y ++ [0]) (r' + 1) (z' + 1) (replicate t 0 ++ 1 :: p)).length := by
      simp [ctape]; try omega
    cases r' with
    | zero =>
      have h4 := stepL M Y (replicate (z' + 2) 0 ++ replicate (t + 1) 1 ++ 0 :: p) hs.u3b
      have hpre' := Reach.cast hpre rfl rfl (g' := Y.length + 1)
        (U' := Y ++ 0 :: (replicate (z' + 2) 0 ++ replicate (t + 1) 1 ++ 0 :: p)) (by simp) (by simp)
      refine ⟨Y.length, Y ++ 0 :: (replicate (z' + 2) 0 ++ replicate (t + 1) 1 ++ 0 :: p),
        hpre'.trans (Reach.of_step h4), by simp, ?_⟩
      rw [← hlen]; simp
    | succ r'' =>
      have h4 := tick_back M hs.u3a hs.u4a hs.u4b (Y ++ [0]) (0 :: p) r'' z' t
      obtain ⟨h, T, h5, h6, h7⟩ := ih (by omega) Y (r'' + 1) (z' + 2) (by omega) (by omega) (by omega)
      rw [hp2] at h5 h7
      have h5' := Reach.cast h5 (g := (Y ++ [0]).length + (r'' + 1) + (z' + 2) + 2)
        (U := (Y ++ [0]) ++ replicate (r'' + 1) 1 ++ replicate (z' + 2) 0 ++ replicate (t + 1) 1 ++ 0 :: p)
        rfl (by simp [ctape, replicate_succ]) rfl rfl
      refine ⟨h, T, hpre.trans (h4.trans h5'), h6, ?_⟩
      rw [h7, ← hlen]; simp [ctape]; try omega

end DLBAParity.HwDec4

/-!
# S6U the raw part of the full machine: specs of dispatch, pre-check P, the count-down cycle and the restore.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4 DLBAParity.HwDec6.Raw

theorem rawR {r r' : Fin m} {c c' : Cell} {d : Dir} (h : prog.δR r c = some (.inr r', c', d)) :
    CM.δ (ix (.raw r)) c = some (ix (.raw r'), c', d) := comp_raw prog h

abbrev RS (r : Fin m) : Fin (encSt p m).size := ix (.raw r)

theorem iterH : IterSpec CM (RS rpP1_h) (RS rpQ1_h) (RS rpQ2_h) (RS rpQ3_h) (RS rpQ4_h) (RS rpQ5_h) (RS rpQ6_h)
    (RS rpQ7_h) (RS rpQ8_h) (RS rpQ9_h) (RS rO0) := by
  constructor <;> exact rawR (by decide)
theorem iterX1 : IterSpec CM (RS rpP1_x1) (RS rpQ1_x1) (RS rpQ2_x1) (RS rpQ3_x1) (RS rpQ4_x1) (RS rpQ5_x1)
    (RS rpQ6_x1) (RS rpQ7_x1) (RS rpQ8_x1) (RS rpQ9_x1) (RS rO0) := by
  constructor <;> exact rawR (by decide)
theorem iterX2 : IterSpec CM (RS rpP1_x2) (RS rpQ1_x2) (RS rpQ2_x2) (RS rpQ3_x2) (RS rpQ4_x2) (RS rpQ5_x2)
    (RS rpQ6_x2) (RS rpQ7_x2) (RS rpQ8_x2) (RS rpQ9_x2) (RS rO0) := by
  constructor <;> exact rawR (by decide)
theorem iterX3 : IterSpec CM (RS rpP1_x3) (RS rpQ1_x3) (RS rpQ2_x3) (RS rpQ3_x3) (RS rpQ4_x3) (RS rpQ5_x3)
    (RS rpQ6_x3) (RS rpQ7_x3) (RS rpQ8_x3) (RS rpQ9_x3) (RS rO0) := by
  constructor <;> exact rawR (by decide)
theorem iterX4 : IterSpec CM (RS rpP1_x4) (RS rpQ1_x4) (RS rpQ2_x4) (RS rpQ3_x4) (RS rpQ4_x4) (RS rpQ5_x4)
    (RS rpQ6_x4) (RS rpQ7_x4) (RS rpQ8_x4) (RS rpQ9_x4) (RS rO0) := by
  constructor <;> exact rawR (by decide)
theorem holeH : HoleSpec CM (RS rpQ9_h) (RS rpQ10) (RS rpQ11) (RS rpQ12) (RS rpH2) (RS rpP1_h) (RS rpP1_x1) := by
  constructor <;> exact rawR (by decide)
theorem cycP : CycSpec CM (RS rpD) (RS rpU1) (RS rpU2) (RS rpU3) (RS rpU4) (RS rpV1) (RS rpV2) (RS rpV3)
    (RS rpE) (RS rO0) := by
  constructor <;> exact rawR (by decide)
theorem x9_1 : CM.δ (RS rpQ9_x1) (.work 0) = some (RS rpP1_x2, .work 1, .R) := rawR (by decide)
theorem x9_2 : CM.δ (RS rpQ9_x2) (.work 0) = some (RS rpP1_x3, .work 1, .R) := rawR (by decide)
theorem x9_3 : CM.δ (RS rpQ9_x3) (.work 0) = some (RS rpP1_x4, .work 1, .R) := rawR (by decide)
theorem x9_4 : CM.δ (RS rpQ9_x4) (.work 0) = some (RS rpD, .work 1, .R) := rawR (by decide)

end DLBAParity.HwDec6.Loop

/-!
# S6U threshold chains (n ≤ 6), generic: states `c 0 … c v` count the ones of the R-block.
-/
namespace DLBAParity.HwDec6.Chain
open DLBAParity.HwDec4

variable {q : Nat} (M : Machine q) (c : Nat → Fin q) (v : Nat) (o0 o1 : Fin q)

/-- The chain table: `c k` (k < v) steps right over a one; reading 0 → `o0`; `c v` → `o1`. -/
structure ChainSpec : Prop where
  one : ∀ k, k < v → M.δ (c k) (.work 1) = some (c (k + 1), .work 1, .R)
  zero : ∀ k, k < v → M.δ (c k) (.work 0) = some (o0, .work 0, .L)
  top : ∀ a : Fin 2, M.δ (c v) (.work a) = some (o1, .work a, .L)

theorem chain_walk (hc : ChainSpec M c v o0 o1) (A B : List (Fin 2)) :
    ∀ j, j ≤ v → Reach M ⟨c 0, A.length + 1, A ++ List.replicate j 1 ++ B⟩
      ⟨c j, A.length + 1 + j, A ++ List.replicate j 1 ++ B⟩
  | 0, _ => by simpa using Reach.refl M _
  | j + 1, hj => by
    have ih := chain_walk hc A (1 :: B) j (by omega)
    have hs := stepR M (A ++ List.replicate j 1) B (hc.one j (by omega))
    have e : A ++ List.replicate (j + 1) 1 ++ B = A ++ List.replicate j 1 ++ 1 :: B := by
      simp [List.replicate_succ']
    rw [e]
    refine ih.trans (Reach.cast (Reach.of_step hs) (by simp <;> omega) (by simp) (by simp <;> omega) (by simp))

/-- **Chain**: with the R-block `1^R 0 …` right of `A` (head on its first cell), answer state `o1` iff `v ≤ R`. -/
theorem chain (hc : ChainSpec M c v o0 o1) (A B : List (Fin 2)) (R : Nat) :
    (v ≤ R → Reach M ⟨c 0, A.length + 1, A ++ List.replicate R 1 ++ 0 :: B⟩
        ⟨o1, A.length + v, A ++ List.replicate R 1 ++ 0 :: B⟩) ∧
    (R < v → Reach M ⟨c 0, A.length + 1, A ++ List.replicate R 1 ++ 0 :: B⟩
        ⟨o0, A.length + R, A ++ List.replicate R 1 ++ 0 :: B⟩) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, B', hB⟩ : ∃ a B', List.replicate (R - v) (1 : Fin 2) ++ 0 :: B = a :: B' := by
      cases hR : R - v with
      | zero => exact ⟨0, B, rfl⟩
      | succ r => exact ⟨1, List.replicate r 1 ++ 0 :: B, by simp [List.replicate_succ]⟩
    have e : A ++ List.replicate R 1 ++ 0 :: B = A ++ List.replicate v 1 ++ a :: B' := by
      rw [show R = v + (R - v) by omega, ← List.replicate_append_replicate]
      simp only [List.append_assoc] at hB ⊢; rw [hB]
    rw [e]
    have w := chain_walk M c v o0 o1 hc A (a :: B') v (Nat.le_refl _)
    have hs := stepL M (A ++ List.replicate v 1) B' (hc.top a)
    refine w.trans (Reach.cast (Reach.of_step hs) (by simp <;> omega) (by simp) (by simp <;> omega) (by simp))
  · have w := chain_walk M c v o0 o1 hc A (0 :: B) R (by omega)
    have hs := stepL M (A ++ List.replicate R 1) B (hc.zero R h)
    refine w.trans (Reach.cast (Reach.of_step hs) (by simp <;> omega) (by simp) (by simp <;> omega) (by simp))

end DLBAParity.HwDec6.Chain

/-!
# S6U dispatch + pre-check P, concrete: for n ≥ 7, answer 0 when `R < 2^(n+4) + 2n + 11`, otherwise the
input is restored and the machine is in `bS0` on cell `n + R + 1`.
-/
namespace DLBAParity.HwDec6.Loop
open DLBAParity.HwDec6 DLBAParity.HwDec4 DLBAParity.HwDec6.Raw

/-- Answer 0 from raw `O0` anywhere on a nonempty tape. -/
theorem out0 (C D : List (Fin 2)) (hne : C ++ D ≠ []) :
    ∃ T', Reach CM ⟨RS rO0, C.length, C ++ D⟩ ⟨RS rZ, 0, 0 :: T'⟩ ∧ step CM ⟨RS rZ, 0, 0 :: T'⟩ = none := by
  obtain ⟨a0, T0, hT⟩ : ∃ a0 T0, C ++ D = a0 :: T0 := by
    cases h : C ++ D with
    | nil => exact absurd h hne
    | cons a l => exact ⟨a, l, rfl⟩
  have r1 := O0_walk C.length C D rfl
  have r2 := Reach.of_step (stepLend CM (C ++ D) O0_l)
  have r3 := Reach.of_step (stepL CM [] T0 (OW0_w a0))
  rw [hT] at r1 r2 ⊢
  refine ⟨T0, r1.trans (r2.trans (by simpa using r3)), ?_⟩
  simp [step, read, Z_none]

def dsS (k : Nat) : Fin (encSt p m).size :=
  RS ([rds0, rds1, rds2, rds3, rds4, rds5, rds6, rpS0].getD k rpS0)

theorem ds_one : ∀ k, k < 7 → CM.δ (dsS k) (.work 1) = some (dsS (k + 1), .work 1, .R)
  | 0, _ => rawR (by decide) | 1, _ => rawR (by decide) | 2, _ => rawR (by decide) | 3, _ => rawR (by decide)
  | 4, _ => rawR (by decide) | 5, _ => rawR (by decide) | 6, _ => rawR (by decide)
  | k + 7, h => absurd h (by omega)

theorem pS0_1 : CM.δ (RS rpS0) (.work 1) = some (RS rpS0, .work 1, .R) := rawR (by decide)
theorem pS0_0 : CM.δ (RS rpS0) (.work 0) = some (RS rpS1, .work 0, .R) := rawR (by decide)
theorem pS1_0 : CM.δ (RS rpS1) (.work 0) = some (RS rO0, .work 0, .L) := rawR (by decide)
theorem pS1_1 : CM.δ (RS rpS1) (.work 1) = some (RS rpP1_h, .work 1, .R) := rawR (by decide)
theorem pE_0 : CM.δ (RS rpE) (.work 0) = some (RS rpE, .work 1, .R) := rawR (by decide)
theorem pE_1 : CM.δ (RS rpE) (.work 1) = some (RS rpE, .work 1, .R) := rawR (by decide)
theorem pE_r : CM.δ (RS rpE) .rend = some (RS rpR1, .rend, .L) := rawR (by decide)
theorem pR1_1 : CM.δ (RS rpR1) (.work 1) = some (RS rpR2, .work 0, .L) := rawR (by decide)
theorem pR2_1 : CM.δ (RS rpR2) (.work 1) = some (RS rbS0, .work 0, .L) := rawR (by decide)

def Iin (n R : Nat) : List (Fin 2) := List.replicate n 1 ++ 0 :: List.replicate R 1 ++ [0, 0]

/-- Dispatch for n ≥ 7, then `pS0`/`pS1`: `R = 0` → `O0`; else `pP1_h` on the first R-cell. -/
theorem p_entry (n R : Nat) (hn : 7 ≤ n) :
    (R = 0 → Reach CM ⟨dsS 0, 1, Iin n R⟩ ⟨RS rO0, n + 1, Iin n R⟩) ∧
    (1 ≤ R → Reach CM ⟨dsS 0, 1, Iin n R⟩ ⟨RS rpP1_h, n + 3, Iin n R⟩) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = 7 + n' := ⟨n - 7, by omega⟩
  have eI : Iin (7 + n') R = List.replicate 7 1 ++ (List.replicate n' 1 ++ 0 :: (List.replicate R 1 ++ [0, 0])) := by
    simp only [Iin, ← List.replicate_append_replicate, List.append_assoc, List.cons_append]
  have eI2 : Iin (7 + n') R = List.replicate (7 + n') 1 ++ 0 :: (List.replicate R 1 ++ [0, 0]) := by
    simp only [Iin, List.append_assoc, List.cons_append]
  have l := ladderR CM dsS 7 ds_one [] (List.replicate n' 1 ++ 0 :: (List.replicate R 1 ++ [0, 0])) 7 (Nat.le_refl _)
  have w := walkR CM pS0_1 n' (List.replicate 7 1) (0 :: (List.replicate R 1 ++ [0, 0]))
  have s1 := stepR CM (List.replicate (7 + n') 1) (List.replicate R 1 ++ [0, 0]) pS0_0
  have pre : Reach CM ⟨dsS 0, 1, Iin (7 + n') R⟩ ⟨RS rpS1, 7 + n' + 2, Iin (7 + n') R⟩ := by
    rw [eI]
    refine (Reach.cast l rfl (by simp) rfl rfl).trans ?_
    refine (Reach.cast w (by simp) (by simp) rfl rfl).trans ?_
    rw [← eI, eI2]
    exact Reach.cast (Reach.of_step s1) (by simp <;> omega) (by rw [← List.replicate_append_replicate] <;> simp) (by simp)
      rfl
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · subst h0
    have s2 := stepL CM (List.replicate (7 + n') 1 ++ [0]) [0] pS1_0
    exact pre.trans (Reach.cast (Reach.of_step s2) (by simp <;> omega) (by simp [Iin]) (by simp <;> omega) (by simp [Iin]))
  · obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
    have s2 := stepR CM (List.replicate (7 + n') 1 ++ [0]) (List.replicate R' 1 ++ [0, 0]) pS1_1
    exact pre.trans (Reach.cast (Reach.of_step s2) (by simp <;> omega) (by simp [Iin, List.replicate_succ]) (by simp <;> omega)
      (by simp [Iin, List.replicate_succ]))

/-- `xiter` in split form. -/
theorem xstep {q : Nat} {M : Machine q} {P1 Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 F Nx : Fin q}
    (hi : IterSpec M P1 Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 F) (h9 : M.δ Q9 (.work 0) = some (Nx, .work 1, .R))
    (X : List (Fin 2)) (r z c : Nat) (A B : List (Fin 2))
    (hAB : A ++ B = X ++ 0 :: List.replicate r 1 ++ List.replicate (z + 1) 0 ++ List.replicate c 1) (hr : 1 ≤ r) :
    (3 ≤ r → ∃ A' B', A' ++ B' = X ++ 0 :: List.replicate (r - 2) 1 ++ List.replicate (z + 2) 0 ++
        List.replicate (c + 1) 1 ∧ Reach M ⟨P1, A.length + 1, A ++ B⟩ ⟨Nx, A'.length + 1, A' ++ B'⟩) ∧
    (r < 3 → ∃ C D, Reach M ⟨P1, A.length + 1, A ++ B⟩ ⟨F, C.length, C ++ D⟩ ∧ (C ++ D).length = (A ++ B).length) := by
  obtain ⟨h1, h2⟩ := xiter hi h9 X r z c A B hAB hr
  refine ⟨fun h3 => ⟨X ++ 0 :: List.replicate (r - 2) 1 ++ List.replicate (z + 2) 0 ++ [1], List.replicate c 1,
    by simp [List.replicate_succ], Reach.cast (h1 h3) rfl rfl (by simp <;> omega) (by simp [List.replicate_succ])⟩, h2⟩

theorem len_pos (A B : List (Fin 2)) (h : 0 < (A ++ B).length) (C D : List (Fin 2))
    (e : (C ++ D).length = (A ++ B).length) : C ++ D ≠ [] := by
  intro h'; rw [h', List.length_nil] at e; omega

/-- The exact restore after a successful cycle. -/
theorem restoreP (X : List (Fin 2)) (k z c t : Nat) (ht : t + 1 = k + z + c) (hc : 1 ≤ c) :
    Reach CM ⟨RS rpE, (X ++ List.replicate k 1).length + 1, X ++ List.replicate k 1 ++ List.replicate z 0 ++ 1 :: List.replicate c 1⟩
      ⟨RS rbS0, (X ++ List.replicate t 1).length, X ++ List.replicate t 1 ++ [0, 0]⟩ := by
  obtain ⟨u, hu⟩ : ∃ u, t = k + u := ⟨t - k, by omega⟩
  have w := walkR_set1 CM pE_0 pE_1 (List.replicate z 0 ++ 1 :: List.replicate c 1) (X ++ List.replicate k 1)
  have hN : (List.replicate z (0 : Fin 2) ++ 1 :: List.replicate c 1).length = u + 2 := by simp; omega
  rw [hN] at w
  generalize hL : X ++ List.replicate t 1 = L
  have eL : X ++ List.replicate k 1 ++ List.replicate (u + 2) 1 = L ++ [1] ++ [1] := by
    rw [← hL, List.replicate_succ', List.replicate_succ', hu, ← List.replicate_append_replicate]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [eL] at w
  have sr := stepRend CM (L ++ [1] ++ [1]) pE_r
  have s1 := stepL CM (L ++ [1]) [] pR1_1
  have s2 := stepL CM L [0] pR2_1
  have hlen : (X ++ List.replicate k 1 ++ (List.replicate z 0 ++ 1 :: List.replicate c 1)).length = (L ++ [1] ++ [1]).length := by
    rw [← hL]; simp; omega
  rw [hlen] at w
  refine (Reach.cast w rfl (by simp) rfl rfl).trans (Reach.step_trans sr ?_)
  refine Reach.step_trans (by simpa using s1) ?_
  exact Reach.cast (Reach.of_step s2) (by simp) (by simp) (by rw [← hL]) (by simp)

theorem lenX (n r R' a b c : Nat) (h : a + b + c = R' + 3) :
    (List.replicate n (1 : Fin 2) ++ 0 :: List.replicate a 1 ++ List.replicate b 0 ++ List.replicate c 1).length =
      (List.replicate n (1 : Fin 2) ++ [0, 1] ++ (List.replicate R' 1 ++ [0, 0])).length := by
  simp; omega

/-- **Pre-check P after entry.** -/
theorem p_main (n R : Nat) (hn : 7 ≤ n) (hR : 1 ≤ R) :
    (2 ^ (n + 4) + 2 * n + 11 ≤ R → Reach CM ⟨RS rpP1_h, n + 3, Iin n R⟩ ⟨RS rbS0, n + R + 1, Iin n R⟩) ∧
    (R < 2 ^ (n + 4) + 2 * n + 11 → ∃ C D, Reach CM ⟨RS rpP1_h, n + 3, Iin n R⟩ ⟨RS rO0, C.length, C ++ D⟩ ∧
      C ++ D ≠ []) := by
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  have hIin : Iin n (R' + 1) = (List.replicate n 1 ++ [0, 1]) ++ (List.replicate R' 1 ++ [0, 0]) := by
    simp [Iin, List.replicate_succ]
  have hlen : 0 < (Iin n (R' + 1)).length := by simp [Iin]; omega
  have start : ∀ (s s' : Fin (encSt p m).size) h' T',
      Reach CM ⟨s, (List.replicate n (1 : Fin 2) ++ [0, 1]).length + 1, (List.replicate n 1 ++ [0, 1]) ++ (List.replicate R' 1 ++ [0, 0])⟩ ⟨s', h', T'⟩ →
      Reach CM ⟨s, n + 3, Iin n (R' + 1)⟩ ⟨s', h', T'⟩ := by
    intro s s' h' T' r; exact Reach.cast r (by simp) hIin.symm rfl rfl
  obtain ⟨H1, H2⟩ := hphase iterH holeH n (R' + 1) (by omega) n 0 (by omega) _ _
    (by rw [← hIin]; simp [Iin, hY, List.replicate_succ]) (by omega)
  refine ⟨fun hT => ?_, fun hT => ?_⟩
  · obtain ⟨A1, B1, e1, r1⟩ := H1 (by have := Nat.one_le_two_pow (n := n + 4); omega)
    generalize hr : R' + 1 - 2 * (n + 1) = r at e1
    have h2p := Nat.one_le_two_pow (n := n + 4)
    have hr9 : 2 ^ (n + 4) + 9 ≤ r := by rw [← hr]; omega
    obtain ⟨A2, B2, e2, r2⟩ := (xstep iterX1 x9_1 (List.replicate n 1) r (n + 2) (n + 1) A1 B1 e1 (by omega)).1 (by omega)
    obtain ⟨A3, B3, e3, r3⟩ := (xstep iterX2 x9_2 (List.replicate n 1) (r - 2) (n + 3) (n + 2) A2 B2 e2 (by omega)).1 (by omega)
    obtain ⟨A4, B4, e4, r4⟩ := (xstep iterX3 x9_3 (List.replicate n 1) (r - 2 - 2) (n + 4) (n + 3) A3 B3 e3 (by omega)).1 (by omega)
    have r5 := (xiter iterX4 x9_4 (List.replicate n 1) (r - 2 - 2 - 2) (n + 5) (n + 4) A4 B4 e4 (by omega)).1 (by omega)
    -- the cycle
    have hv : 2 ^ (n + 4) - 1 < 2 ^ (n + 4) := by have := Nat.one_le_two_pow (n := n + 4); omega
    have cy := cycle_ok cycP (n + 4) (2 ^ (n + 4) - 1) hv (List.replicate n 1 ++ [0]) (r - 8) (n + 7)
      (by have := Nat.one_le_two_pow (n := n + 4); omega) (by omega)
    rw [encL_max] at cy
    have r6 : Reach CM ⟨RS rpP1_h, n + 3, Iin n (R' + 1)⟩
        ⟨RS rpE, (List.replicate n (1 : Fin 2) ++ [0]).length + (r - 8) - (2 ^ (n + 4) - 1),
          ctape (List.replicate n 1 ++ [0]) (r - 8 - (2 ^ (n + 4) - 1) - 1) (n + 7 + (2 ^ (n + 4) - 1) + 1)
            (List.replicate (n + 4) 1)⟩ := by
      refine start _ _ _ _ (r1.trans (r2.trans (r3.trans (r4.trans (r5.trans ?_)))))
      refine Reach.cast cy ?_ ?_ rfl rfl
      · simp; omega
      · simp [ctape, List.replicate_succ, show r - 2 - 2 - 2 - 2 = r - 8 by omega]
    -- restore
    have rs := restoreP (List.replicate n 1 ++ [0]) (r - 8 - (2 ^ (n + 4) - 1) - 1) (n + 7 + (2 ^ (n + 4) - 1) + 1)
      (n + 4) (R' + 1) (by omega) (by omega)
    refine r6.trans (Reach.cast rs ?_ (by simp [ctape]) ?_ ?_)
    · simp; omega
    · simp; omega
    · simp [Iin]
  · have hne : ∀ C D : List (Fin 2), (C ++ D).length = (List.replicate n (1 : Fin 2) ++ [0, 1] ++ (List.replicate R' 1 ++ [0, 0])).length →
        C ++ D ≠ [] := fun C D e => len_pos (List.replicate n (1 : Fin 2) ++ [0, 1]) (List.replicate R' 1 ++ [0, 0]) (by simp; omega) C D e
    have fin : ∀ (s : Fin (encSt p m).size) h' T', Reach CM ⟨RS rpP1_h, (List.replicate n (1 : Fin 2) ++ [0, 1]).length + 1,
        List.replicate n 1 ++ [0, 1] ++ (List.replicate R' 1 ++ [0, 0])⟩ ⟨s, h', T'⟩ →
        (∃ C D, Reach CM ⟨s, h', T'⟩ ⟨RS rO0, C.length, C ++ D⟩ ∧ C ++ D ≠ []) →
        ∃ C D, Reach CM ⟨RS rpP1_h, n + 3, Iin n (R' + 1)⟩ ⟨RS rO0, C.length, C ++ D⟩ ∧ C ++ D ≠ [] := by
      intro s h' T' r ⟨C, D, r', h⟩; exact ⟨C, D, start _ _ _ _ (r.trans r'), h⟩
    by_cases hh : R' + 1 < 2 * n + 3
    · obtain ⟨C, D, r1, hl⟩ := H2 hh
      exact fin _ _ _ (Reach.refl _ _) ⟨C, D, r1, hne C D hl⟩
    have g0 : 2 * n + 3 ≤ R' + 1 := by omega
    obtain ⟨A1, B1, e1, r1⟩ := H1 g0
    generalize hr : R' + 1 - 2 * (n + 1) = r at e1
    have hl1 : (A1 ++ B1).length = (List.replicate n (1 : Fin 2) ++ [0, 1] ++ (List.replicate R' 1 ++ [0, 0])).length := by
      have q1 : (r) + (n + 2 + 1) + (n + 1) = R' + 3 := by omega
      rw [e1]; exact lenX n r R' _ _ _ q1
    have g1 : 1 ≤ r := by omega
    have h2p := Nat.one_le_two_pow (n := n + 4)
    have P2 : 3 ≤ r → 1 ≤ r - 2 ∧ (r - 2) + (n + 2 + 2) + (n + 1 + 1) = R' + 3 := by omega
    have P3 : 3 ≤ r - 2 → 1 ≤ r - 2 - 2 ∧ (r - 2 - 2) + (n + 3 + 2) + (n + 2 + 1) = R' + 3 := by omega
    have P4 : 3 ≤ r - 2 - 2 → 1 ≤ r - 2 - 2 - 2 ∧ (r - 2 - 2 - 2) + (n + 4 + 2) + (n + 3 + 1) = R' + 3 := by omega
    have P5 : 3 ≤ r - 2 - 2 - 2 → 1 ≤ r - 8 ∧ r - 8 ≤ 2 ^ (n + 4) - 1 + 1 ∧ r - 2 - 2 - 2 - 2 = r - 8 := by omega
    have hv : 2 ^ (n + 4) - 1 < 2 ^ (n + 4) := by omega
    obtain ⟨x1a, x1b⟩ := xstep iterX1 x9_1 (List.replicate n 1) r (n + 2) (n + 1) A1 B1 e1 g1
    rcases Nat.lt_or_ge (r) 3 with h1 | h1
    · obtain ⟨C, D, r2, hl⟩ := x1b h1
      exact fin _ _ _ r1 ⟨C, D, r2, hne C D (hl.trans hl1)⟩
    obtain ⟨A2, B2, e2, r2⟩ := x1a h1
    have hl2 : (A2 ++ B2).length = (List.replicate n (1 : Fin 2) ++ [0, 1] ++ (List.replicate R' 1 ++ [0, 0])).length := by
      have q2 := (P2 h1).2
      rw [e2]; exact lenX n r R' _ _ _ q2
    have g2 := (P2 h1).1
    obtain ⟨x2a, x2b⟩ := xstep iterX2 x9_2 (List.replicate n 1) (r - 2) (n + 3) (n + 2) A2 B2 e2 g2
    rcases Nat.lt_or_ge (r - 2) 3 with h2 | h2
    · obtain ⟨C, D, r3, hl⟩ := x2b h2
      exact fin _ _ _ (r1.trans r2) ⟨C, D, r3, hne C D (hl.trans hl2)⟩
    obtain ⟨A3, B3, e3, r3⟩ := x2a h2
    have hl3 : (A3 ++ B3).length = (List.replicate n (1 : Fin 2) ++ [0, 1] ++ (List.replicate R' 1 ++ [0, 0])).length := by
      have q3 := (P3 h2).2
      rw [e3]; exact lenX n r R' _ _ _ q3
    have g3 := (P3 h2).1
    obtain ⟨x3a, x3b⟩ := xstep iterX3 x9_3 (List.replicate n 1) (r - 2 - 2) (n + 4) (n + 3) A3 B3 e3 g3
    rcases Nat.lt_or_ge (r - 2 - 2) 3 with h3 | h3
    · obtain ⟨C, D, r4, hl⟩ := x3b h3
      exact fin _ _ _ (r1.trans (r2.trans r3)) ⟨C, D, r4, hne C D (hl.trans hl3)⟩
    obtain ⟨A4, B4, e4, r4⟩ := x3a h3
    have hl4 : (A4 ++ B4).length = (List.replicate n (1 : Fin 2) ++ [0, 1] ++ (List.replicate R' 1 ++ [0, 0])).length := by
      have q4 := (P4 h3).2
      rw [e4]; exact lenX n r R' _ _ _ q4
    have g4 := (P4 h3).1
    obtain ⟨x4a, x4b⟩ := xiter iterX4 x9_4 (List.replicate n 1) (r - 2 - 2 - 2) (n + 5) (n + 4) A4 B4 e4 g4
    rcases Nat.lt_or_ge (r - 2 - 2 - 2) 3 with h4 | h4
    · obtain ⟨C, D, r5, hl⟩ := x4b h4
      exact fin _ _ _ (r1.trans (r2.trans (r3.trans r4))) ⟨C, D, r5, hne C D (hl.trans hl4)⟩
    have r5 := x4a h4
    obtain ⟨g6, g7, g9⟩ := P5 h4
    have g8 : 1 ≤ n + 7 := Nat.le_add_left 1 (n + 6)
    obtain ⟨h', T', cf, hhT, hTl⟩ := cycle_fail cycP (n + 4) (2 ^ (n + 4) - 1) hv (List.replicate n 1) (r - 8) (n + 7)
      g6 g7 g8
    rw [encL_max] at cf
    refine fin _ _ _ (r1.trans (r2.trans (r3.trans (r4.trans r5)))) ⟨T'.take h', T'.drop h', ?_, ?_⟩
    · rw [List.take_append_drop, List.length_take, Nat.min_eq_left hhT]
      refine Reach.cast cf ?_ ?_ rfl rfl
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, g9]
        omega
      · simp [ctape, List.replicate_succ, g9]
    · rw [List.take_append_drop]; intro h0; rw [h0] at hTl; simp [ctape] at hTl

end DLBAParity.HwDec6.Loop
