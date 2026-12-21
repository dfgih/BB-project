import DLBAProofs.ChampBase

/-!
# Run segments of `champ k`: block, left sweep (LS), right sweep = decrement (RS),
rounds, the count-down, the zero round, the up-counter and the final sweep.
All lemmas hold for every tape length (no binary arithmetic: costs are recursive
functions on the tape word, cell 1 first).
-/
namespace DLBAParity.Champ
open DLBAParity

theorem run_eq {q : Nat} (M : Machine q) {n n' : Nat} {s s2 s2' : Fin q} {h h' h2 h2' : Nat}
    {tp tp' tp2 tp2' : List (Fin 2)} (hr : run M n ⟨s, h, tp⟩ = some ⟨s2, h2, tp2⟩)
    (e1 : n = n') (e2 : h = h') (e3 : tp = tp') (e0 : s2 = s2') (e4 : h2 = h2') (e5 : tp2 = tp2') :
    run M n' ⟨s, h', tp'⟩ = some ⟨s2', h2', tp2'⟩ := by
  subst e1 e2 e3 e0 e4 e5; exact hr

theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

section seg
variable (k : Nat)

/-! ## The block: `D` on the left marker reaches `C` on cell 1 -/
theorem pairS (tp : List (Fin 2)) (n : Nat) (h5 : 5 ≤ n) (hlt : n + 1 < 2*k+5) (hp : n % 2 = 1) :
    run (champ k) (2 * tp.length + 1) (⟨⟨n, by omega⟩, 1, tp⟩ : Config (2*k+5)) =
      some ⟨⟨n+1, hlt⟩, 0, tp⟩ := by
  have e1 := passR (champ k) ⟨n, by omega⟩ (dSR' k n h5 (by omega) hp) tp.length tp 1
    (by omega) (by omega)
  have e2 := stepRend' (champ k) (⟨n, by omega⟩ : Fin (2*k+5)) ⟨n+1, hlt⟩ tp (tp.length + 1)
    tp.length rfl rfl (dSRr' k n h5 (by omega) hp)
  have e3 := passL (champ k) (⟨n+1, hlt⟩ : Fin (2*k+5)) (dSL' k (n+1) (by omega) hlt (by omega))
    tp.length tp (Nat.le_refl _)
  exact run_chain (champ k) e1 (run_chain (champ k) e2 e3 rfl) (by omega)

theorem chainS (tp : List (Fin 2)) :
    ∀ (d n : Nat) (h5 : 5 ≤ n) (hp : n % 2 = 1) (hd : n + 2 * (d + 1) = 2*k+5),
    run (champ k) ((d + 1) * (2 * tp.length + 2)) (⟨⟨n, by omega⟩, 1, tp⟩ : Config (2*k+5)) =
      some ⟨stC k, 1, tp⟩ := by
  intro d
  induction d with
  | zero =>
    intro n h5 hp hd
    have e1 := pairS k tp n h5 (by omega) hp
    have e2 := run_one (champ k) _ _ (step_lendR (champ k) (⟨n+1, by omega⟩ : Fin (2*k+5))
      (stC k) tp (dSLl_last' k (n+1) (by omega) (by omega) (by omega) (by omega)))
    exact run_chain (champ k) e1 e2 (by omega)
  | succ d ih =>
    intro n h5 hp hd
    have e1 := pairS k tp n h5 (by omega) hp
    have e2 := run_one (champ k) _ _ (step_lendR (champ k) (⟨n+1, by omega⟩ : Fin (2*k+5))
      (⟨n+2, by omega⟩ : Fin (2*k+5)) tp (dSLl' k (n+1) (by omega) (by omega) (by omega)))
    have e3 := ih (n+2) (by omega) (by omega) (by omega)
    have e12 := run_chain (champ k) e1 e2 rfl
    refine run_chain (champ k) e12 e3 ?_
    grind

/-- The cost of one use of the left-marker entry of `D` (1 step plus `k` sweep pairs). -/
def blk (L : Nat) : Nat := 2 * k * (L + 1) + 1

theorem block (tp : List (Fin 2)) :
    run (champ k) (blk k tp.length) (⟨stD k, 0, tp⟩ : Config (2*k+5)) = some ⟨stC k, 1, tp⟩ := by
  unfold blk
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have := run_one (champ 0) _ _ (step_lendR (champ 0) (stD 0) (stC 0) tp (dDl0))
    simpa using this
  · have e1 := run_one (champ k) _ _ (step_lendR (champ k) (stD k)
      (⟨5, by omega⟩ : Fin (2*k+5)) tp (dDl k hk))
    have e2 := chainS k tp (k-1) 5 (by omega) (by omega) (by omega)
    refine run_chain (champ k) e1 e2 ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
    simp only [Nat.add_sub_cancel]
    grind
end seg

/-! ## Word functions -/
/-- State reached by the leftward sweep (true = B), processing the word from its right end. -/
def lsS : List (Fin 2) → Bool
  | [] => false
  | x :: w => if x.val = 0 then false else !(lsS w)

/-- Steps of the leftward sweep over the word (from D on its last cell to its left edge). -/
def lsC : List (Fin 2) → Nat
  | [] => 0
  | x :: w => lsC w + (if x.val = 0 then (if lsS w then 3 else 1) else 1)

/-- Full cost of the leftward sweep including the left-marker detour when it ends in B. -/
def lsCost (w : List (Fin 2)) : Nat := lsC w + (if lsS w then 4 else 0)

def isZ : List (Fin 2) → Bool
  | [] => true
  | x :: w => if x.val = 0 then isZ w else false

/-- Number of leading zeros. -/
def fz : List (Fin 2) → Nat
  | [] => 0
  | x :: w => if x.val = 0 then fz w + 1 else 0

/-- Steps of the rightward sweep (C from cell 1 to A on the right marker). -/
def rsC : List (Fin 2) → Nat
  | [] => 0
  | x :: w => if x.val = 0 then rsC w + 1 else (if isZ w then w.length + 1 else 2 * fz w + 3 + rsC w)

/-- Binary decrement, most significant bit first. -/
def dec : List (Fin 2) → List (Fin 2)
  | [] => []
  | x :: w => if isZ w then (if x.val = 0 then x :: w else 0 :: List.replicate w.length 1) else x :: dec w

theorem lsS_head (w : List (Fin 2)) (h : lsS w = true) : ∃ w', w = 1 :: w' := by
  cases w with
  | nil => simp [lsS] at h
  | cons x w =>
    refine ⟨w, ?_⟩
    rcases fin2_cases x with rfl | rfl
    · simp [lsS] at h
    · rfl

theorem lsS_rep (m : Nat) : lsS (List.replicate m 0) = false := by
  cases m with
  | zero => rfl
  | succ m => simp [List.replicate_succ, lsS]

theorem lsC_rep (m : Nat) : lsC (List.replicate m 0) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, lsC, lsS_rep, ih]

theorem lsCost_rep (m : Nat) : lsCost (List.replicate m 0) = m := by
  simp [lsCost, lsC_rep, lsS_rep]

theorem isZ_rep (m : Nat) : isZ (List.replicate m 0) = true := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, isZ, ih]

theorem isZ_true (w : List (Fin 2)) (h : isZ w = true) : w = List.replicate w.length 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rcases fin2_cases x with rfl | rfl
    · simp [isZ] at h
      simp [List.replicate_succ]
      exact ih h
    · simp [isZ] at h

theorem isZ_false (w : List (Fin 2)) (h : isZ w = false) :
    ∃ j v, w = List.replicate j 0 ++ 1 :: v ∧ fz w = j := by
  induction w with
  | nil => simp [isZ] at h
  | cons x w ih =>
    rcases fin2_cases x with rfl | rfl
    · simp [isZ] at h
      obtain ⟨j, v, hw, hf⟩ := ih h
      exact ⟨j+1, v, by simp [hw, List.replicate_succ], by simp [fz, hf]⟩
    · exact ⟨0, w, rfl, by simp [fz]⟩

theorem isZ_rep_app (j : Nat) (v : List (Fin 2)) : isZ (List.replicate j 0 ++ v) = isZ v := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ, isZ, ih]

theorem rsC_rep_app (j : Nat) (v : List (Fin 2)) : rsC (List.replicate j 0 ++ v) = j + rsC v := by
  induction j with
  | zero => simp
  | succ j ih => simp [List.replicate_succ, rsC, ih]; omega

theorem dec_rep_app (j : Nat) (v : List (Fin 2)) (h : isZ v = false) :
    dec (List.replicate j 0 ++ v) = List.replicate j 0 ++ dec v := by
  induction j with
  | zero => simp
  | succ j ih => simp [List.replicate_succ, dec, isZ_rep_app, h, ih]

theorem isZ_app (pre v : List (Fin 2)) (h : isZ v = false) : isZ (pre ++ v) = false := by
  induction pre with
  | nil => simpa using h
  | cons x pre ih =>
    rcases fin2_cases x with rfl | rfl
    · simp [isZ, ih]
    · simp [isZ]

theorem dec_app (pre v : List (Fin 2)) (h : isZ v = false) : dec (pre ++ v) = pre ++ dec v := by
  induction pre with
  | nil => simp
  | cons x pre ih => simp [dec, isZ_app pre v h, ih]

section seg2
variable (k : Nat)

def stOf (b : Bool) : Fin (2*k+5) := if b then stB k else stD k

/-! ## LS: the leftward sweep -/
theorem ls_run (R : List (Fin 2)) : ∀ (w pre : List (Fin 2)),
    run (champ k) (lsC w) (⟨stD k, pre.length + w.length, pre ++ w ++ R⟩ : Config (2*k+5)) =
      some ⟨stOf k (lsS w), pre.length, pre ++ w ++ R⟩ := by
  intro w
  induction w with
  | nil => intro pre; simp [lsC, lsS, stOf, run]
  | cons x w ih =>
    intro pre
    rcases fin2_cases x with rfl | rfl
    · cases hs : lsS w
      · have e1 : run (champ k) (lsC w) (⟨stD k, pre.length + 1 + w.length, pre ++ 0 :: (w ++ R)⟩ : Config (2*k+5)) =
            some ⟨stD k, pre.length + 1, pre ++ 0 :: (w ++ R)⟩ :=
          run_eq _ (ih (pre ++ [0])) rfl (by simp) (by simp) (by simp [stOf, hs]) (by simp) (by simp)
        have e2 := stepL_at' (champ k) (stD k) (stD k) pre (w ++ R) 0 0 (pre.length + 1) pre.length
          _ _ rfl rfl rfl rfl (dD0 k)
        exact run_eq _ (run_chain (champ k) e1 e2 rfl) (by simp [lsC, hs]) (by simp; omega)
          (by simp) (by simp [stOf, lsS]) rfl (by simp)
      · obtain ⟨w', rfl⟩ := lsS_head w hs
        have e1 : run (champ k) (lsC (1 :: w')) (⟨stD k, pre.length + 1 + (w'.length + 1), pre ++ 0 :: 1 :: (w' ++ R)⟩ : Config (2*k+5)) =
            some ⟨stB k, pre.length + 1, pre ++ 0 :: 1 :: (w' ++ R)⟩ :=
          run_eq _ (ih (pre ++ [0])) rfl (by simp <;> omega) (by simp) (by simp [stOf, hs]) (by simp) (by simp)
        have e2 := stepR_at' (champ k) (stB k) (stB k) pre (1 :: (w' ++ R)) 0 0 (pre.length + 1)
          (pre.length + 2) _ _ rfl rfl rfl rfl (dB0 k)
        have e3 := stepL_at' (champ k) (stB k) (stD k) (pre ++ [0]) (w' ++ R) 1 1 (pre.length + 2)
          (pre.length + 1) (pre ++ 0 :: 1 :: (w' ++ R)) (pre ++ 0 :: 1 :: (w' ++ R))
          (by simp) (by simp) (by simp) (by simp) (dB1 k)
        have e4 := stepL_at' (champ k) (stD k) (stD k) pre (1 :: (w' ++ R)) 0 0 (pre.length + 1)
          pre.length _ _ rfl rfl rfl rfl (dD0 k)
        have e := run_chain (champ k) e1 (run_chain (champ k) e2 (run_chain (champ k) e3 e4 rfl) rfl) rfl
        exact run_eq _ e (by simp [lsC, hs]) (by simp; omega)
          (by simp) (by simp [stOf, lsS]) rfl (by simp)
    · cases hs : lsS w
      · have e1 : run (champ k) (lsC w) (⟨stD k, pre.length + 1 + w.length, pre ++ 1 :: (w ++ R)⟩ : Config (2*k+5)) =
            some ⟨stD k, pre.length + 1, pre ++ 1 :: (w ++ R)⟩ :=
          run_eq _ (ih (pre ++ [1])) rfl (by simp) (by simp) (by simp [stOf, hs]) (by simp) (by simp)
        have e2 := stepL_at' (champ k) (stD k) (stB k) pre (w ++ R) 1 1 (pre.length + 1) pre.length
          _ _ rfl rfl rfl rfl (dD1 k)
        exact run_eq _ (run_chain (champ k) e1 e2 rfl) (by simp [lsC]) (by simp; omega)
          (by simp) (by simp [stOf, lsS, hs]) rfl (by simp)
      · have e1 : run (champ k) (lsC w) (⟨stD k, pre.length + 1 + w.length, pre ++ 1 :: (w ++ R)⟩ : Config (2*k+5)) =
            some ⟨stB k, pre.length + 1, pre ++ 1 :: (w ++ R)⟩ :=
          run_eq _ (ih (pre ++ [1])) rfl (by simp) (by simp) (by simp [stOf, hs]) (by simp) (by simp)
        have e2 := stepL_at' (champ k) (stB k) (stD k) pre (w ++ R) 1 1 (pre.length + 1) pre.length
          _ _ rfl rfl rfl rfl (dB1 k)
        exact run_eq _ (run_chain (champ k) e1 e2 rfl) (by simp [lsC]) (by simp; omega)
          (by simp) (by simp [stOf, lsS, hs]) rfl (by simp)

/-- LS from D on the last cell to D on the left marker, tape unchanged. -/
theorem ls_full (w : List (Fin 2)) :
    run (champ k) (lsCost w) (⟨stD k, w.length, w⟩ : Config (2*k+5)) = some ⟨stD k, 0, w⟩ := by
  have e1 := ls_run k [] w []
  simp only [List.length_nil, Nat.zero_add, List.nil_append, List.append_nil] at e1
  unfold lsCost
  cases hs : lsS w
  · rw [hs] at e1
    simpa [stOf] using e1
  · rw [hs] at e1
    obtain ⟨w', rfl⟩ := lsS_head w hs
    have m1 := run_one (champ k) _ _ (step_lendR (champ k) (stB k) (stA k) (1 :: w') (dBl k))
    have m2 := stepL_at' (champ k) (stA k) (stE k) [] w' 1 1 1 0 (1 :: w') (1 :: w') rfl rfl rfl rfl (dA1 k)
    have m3 := run_one (champ k) _ _ (step_lendR (champ k) (stE k) (stB k) (1 :: w') (dEl k))
    have m4 := stepL_at' (champ k) (stB k) (stD k) [] w' 1 1 1 0 (1 :: w') (1 :: w') rfl rfl rfl rfl (dB1 k)
    have e := run_chain (champ k) (by simpa [stOf] using e1)
      (run_chain (champ k) m1 (run_chain (champ k) m2 (run_chain (champ k) m3 m4 rfl) rfl) rfl) rfl
    simpa using e
end seg2

end DLBAParity.Champ
