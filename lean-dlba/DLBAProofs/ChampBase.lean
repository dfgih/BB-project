import DLBAParity.Lemmas

/-!
# The 5-state champion base of BB_DLBA(5, L) and its spliced family

`champ k : Machine (2*k+5)`: states A,B,C,D,E = 0..4 are the table
`<RA1RA1LE>LD_<RA0RB1LD---_<RC0RC0RA>LE_<RC0LD1LB>LE_<RB1RC0LE>LA`; for `k ≥ 1`
the left-marker entry of D goes to `k` passive sweep pairs (state `5+2i` sweeps right,
`6+2i` sweeps left), the last of which enters C on cell 1. `champ 0` is the base table.
-/
namespace DLBAParity.Champ
open DLBAParity

def champ (k : Nat) : Machine (2*k+5) where
  δ := fun s cell =>
    if s.val = 0 then
      match cell with
      | .lend => some (⟨0, by omega⟩, .lend, .R)
      | .work a => if a.val = 0 then some (⟨0, by omega⟩, .work 1, .R) else some (⟨4, by omega⟩, .work 1, .L)
      | .rend => some (⟨3, by omega⟩, .rend, .L)
    else if s.val = 1 then
      match cell with
      | .lend => some (⟨0, by omega⟩, .lend, .R)
      | .work a => if a.val = 0 then some (⟨1, by omega⟩, .work 0, .R) else some (⟨3, by omega⟩, .work 1, .L)
      | .rend => none
    else if s.val = 2 then
      match cell with
      | .lend => some (⟨2, by omega⟩, .lend, .R)
      | .work a => if a.val = 0 then some (⟨2, by omega⟩, .work 0, .R) else some (⟨0, by omega⟩, .work 0, .R)
      | .rend => some (⟨4, by omega⟩, .rend, .L)
    else if s.val = 3 then
      match cell with
      | .lend => if hk : k = 0 then some (⟨2, by omega⟩, .lend, .R) else some (⟨5, by omega⟩, .lend, .R)
      | .work a => if a.val = 0 then some (⟨3, by omega⟩, .work 0, .L) else some (⟨1, by omega⟩, .work 1, .L)
      | .rend => some (⟨4, by omega⟩, .rend, .L)
    else if s.val = 4 then
      match cell with
      | .lend => some (⟨1, by omega⟩, .lend, .R)
      | .work a => if a.val = 0 then some (⟨2, by omega⟩, .work 1, .R) else some (⟨4, by omega⟩, .work 0, .L)
      | .rend => some (⟨0, by omega⟩, .rend, .L)
    else if hp : s.val % 2 = 1 then
      match cell with
      | .work a => some (s, .work a, .R)
      | .rend => some (⟨s.val + 1, by have := s.isLt; omega⟩, .rend, .L)
      | .lend => none
    else
      match cell with
      | .work a => some (s, .work a, .L)
      | .lend => some (if hl : s.val = 2*k+4 then ⟨2, by omega⟩ else ⟨s.val + 1, by have := s.isLt; omega⟩, .lend, .R)
      | .rend => none

/-- The 5-state base table. -/
def base5 : Machine 5 := champ 0

section delta
variable (k : Nat)
def stA : Fin (2*k+5) := ⟨0, by omega⟩
def stB : Fin (2*k+5) := ⟨1, by omega⟩
def stC : Fin (2*k+5) := ⟨2, by omega⟩
def stD : Fin (2*k+5) := ⟨3, by omega⟩
def stE : Fin (2*k+5) := ⟨4, by omega⟩

theorem dAl : (champ k).δ (stA k) .lend = some (stA k, .lend, .R) := by simp [champ, stA]
theorem dA0 : (champ k).δ (stA k) (.work 0) = some (stA k, .work 1, .R) := by simp [champ, stA]
theorem dA1 : (champ k).δ (stA k) (.work 1) = some (stE k, .work 1, .L) := by simp [champ, stA, stE]
theorem dAr : (champ k).δ (stA k) .rend = some (stD k, .rend, .L) := by simp [champ, stA, stD]
theorem dBl : (champ k).δ (stB k) .lend = some (stA k, .lend, .R) := by simp [champ, stA, stB]
theorem dB0 : (champ k).δ (stB k) (.work 0) = some (stB k, .work 0, .R) := by simp [champ, stB]
theorem dB1 : (champ k).δ (stB k) (.work 1) = some (stD k, .work 1, .L) := by simp [champ, stB, stD]
theorem dBr : (champ k).δ (stB k) .rend = none := by simp [champ, stB]
theorem dCl : (champ k).δ (stC k) .lend = some (stC k, .lend, .R) := by simp [champ, stC]
theorem dC0 : (champ k).δ (stC k) (.work 0) = some (stC k, .work 0, .R) := by simp [champ, stC]
theorem dC1 : (champ k).δ (stC k) (.work 1) = some (stA k, .work 0, .R) := by simp [champ, stC, stA]
theorem dCr : (champ k).δ (stC k) .rend = some (stE k, .rend, .L) := by simp [champ, stC, stE]
theorem dDl0 : (champ 0).δ (stD 0) .lend = some (stC 0, .lend, .R) := by decide
theorem dDl (hk : 1 ≤ k) : (champ k).δ (stD k) .lend = some (⟨5, by omega⟩, .lend, .R) := by
  have hk0 : ¬ k = 0 := by omega
  simp [champ, stD, hk0]
theorem dD0 : (champ k).δ (stD k) (.work 0) = some (stD k, .work 0, .L) := by simp [champ, stD]
theorem dD1 : (champ k).δ (stD k) (.work 1) = some (stB k, .work 1, .L) := by simp [champ, stD, stB]
theorem dDr : (champ k).δ (stD k) .rend = some (stE k, .rend, .L) := by simp [champ, stD, stE]
theorem dEl : (champ k).δ (stE k) .lend = some (stB k, .lend, .R) := by simp [champ, stE, stB]
theorem dE0 : (champ k).δ (stE k) (.work 0) = some (stC k, .work 1, .R) := by simp [champ, stE, stC]
theorem dE1 : (champ k).δ (stE k) (.work 1) = some (stE k, .work 0, .L) := by simp [champ, stE]
theorem dEr : (champ k).δ (stE k) .rend = some (stA k, .rend, .L) := by simp [champ, stE, stA]

theorem dSR' (n : Nat) (h5 : 5 ≤ n) (hlt : n < 2*k+5) (hp : n % 2 = 1) (a : Fin 2) :
    (champ k).δ ⟨n, hlt⟩ (.work a) = some (⟨n, hlt⟩, .work a, .R) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have h4 : n ≠ 4 := by omega
  simp [champ, h0, h1, h2, h3, h4, hp]

theorem dSRr' (n : Nat) (h5 : 5 ≤ n) (hlt : n < 2*k+5) (hp : n % 2 = 1) :
    (champ k).δ ⟨n, hlt⟩ .rend = some (⟨n+1, by omega⟩, .rend, .L) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have h4 : n ≠ 4 := by omega
  simp [champ, h0, h1, h2, h3, h4, hp]

theorem dSL' (n : Nat) (h5 : 5 ≤ n) (hlt : n < 2*k+5) (hp : n % 2 = 0) (a : Fin 2) :
    (champ k).δ ⟨n, hlt⟩ (.work a) = some (⟨n, hlt⟩, .work a, .L) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have h4 : n ≠ 4 := by omega
  have hp' : ¬ n % 2 = 1 := by omega
  simp [champ, h0, h1, h2, h3, h4, hp']

theorem dSLl' (n : Nat) (h5 : 5 ≤ n) (hlt : n + 1 < 2*k+5) (hp : n % 2 = 0) :
    (champ k).δ ⟨n, by omega⟩ .lend = some (⟨n+1, hlt⟩, .lend, .R) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have h4 : n ≠ 4 := by omega
  have hp' : ¬ n % 2 = 1 := by omega
  have hl : ¬ n = 2*k+4 := by omega
  simp [champ, h0, h1, h2, h3, h4, hp', hl]

theorem dSLl_last' (n : Nat) (h5 : 5 ≤ n) (hlt : n < 2*k+5) (hp : n % 2 = 0) (hl : n = 2*k+4) :
    (champ k).δ ⟨n, hlt⟩ .lend = some (stC k, .lend, .R) := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have h4 : n ≠ 4 := by omega
  have hp' : ¬ n % 2 = 1 := by omega
  subst hl
  simp [champ, h1, h2, h3, stC]
  intro h; exfalso; omega
end delta

/-! ## Generic step and run lemmas -/
theorem run_one {q : Nat} (M : Machine q) (c c' : Config q) (h : step M c = some c') :
    run M 1 c = some c' := by
  show (step M c).bind (run M 0) = some c'
  rw [h]; rfl

theorem run_trans {q : Nat} (M : Machine q) {c c' c'' : Config q} {s t : Nat}
    (h1 : run M s c = some c') (h2 : run M t c' = some c'') :
    run M (s + t) c = some c'' := by
  rw [run_add, h1]
  simp only [Option.bind_some]
  exact h2

theorem run_chain {q : Nat} (M : Machine q) {c c' c'' : Config q} {a b n : Nat}
    (h1 : run M a c = some c') (h2 : run M b c' = some c'') (hn : n = a + b) :
    run M n c = some c'' := by
  subst hn; exact run_trans M h1 h2

theorem run_zero {q : Nat} (M : Machine q) (c : Config q) : run M 0 c = some c := rfl

theorem read_work' {q : Nat} (s : Fin q) (h : Nat) (tp : List (Fin 2)) (a : Fin 2)
    (h1 : 1 ≤ h) (hget : tp[h-1]? = some a) : read (⟨s, h, tp⟩ : Config q) = .work a := by
  unfold read
  have : h ≠ 0 := by omega
  simp [this, hget]

theorem step_wR {q : Nat} (M : Machine q) (s q' : Fin q) (h : Nat) (tp : List (Fin 2))
    (a w : Fin 2) (h1 : 1 ≤ h) (hle : h ≤ tp.length) (hget : tp[h-1]? = some a)
    (hδ : M.δ s (.work a) = some (q', .work w, .R)) :
    step M (⟨s, h, tp⟩ : Config q) = some ⟨q', h + 1, tp.set (h - 1) w⟩ := by
  have hr := read_work' s h tp a h1 hget
  unfold step
  rw [hr, hδ]
  simp [hle]

theorem step_wL {q : Nat} (M : Machine q) (s q' : Fin q) (h : Nat) (tp : List (Fin 2))
    (a w : Fin 2) (h1 : 1 ≤ h) (hget : tp[h-1]? = some a)
    (hδ : M.δ s (.work a) = some (q', .work w, .L)) :
    step M (⟨s, h, tp⟩ : Config q) = some ⟨q', h - 1, tp.set (h - 1) w⟩ := by
  have hr := read_work' s h tp a h1 hget
  have h0 : h ≠ 0 := by omega
  unfold step
  rw [hr, hδ]
  simp [h0]

theorem step_rendL {q : Nat} (M : Machine q) (s q' : Fin q) (tp : List (Fin 2))
    (hδ : M.δ s .rend = some (q', .rend, .L)) :
    step M (⟨s, tp.length + 1, tp⟩ : Config q) = some ⟨q', tp.length, tp⟩ := by
  have hr : read (⟨s, tp.length + 1, tp⟩ : Config q) = .rend := by
    unfold read
    simp
  unfold step
  rw [hr, hδ]
  simp

theorem step_lendR {q : Nat} (M : Machine q) (s q' : Fin q) (tp : List (Fin 2))
    (hδ : M.δ s .lend = some (q', .lend, .R)) :
    step M (⟨s, 0, tp⟩ : Config q) = some ⟨q', 1, tp⟩ := by
  have hr : read (⟨s, 0, tp⟩ : Config q) = .lend := by
    unfold read
    simp
  unfold step
  rw [hr, hδ]
  simp

theorem step_lend_none {q : Nat} (M : Machine q) (s : Fin q) (tp : List (Fin 2))
    (hδ : M.δ s .lend = none) : step M (⟨s, 0, tp⟩ : Config q) = none := by
  have hr : read (⟨s, 0, tp⟩ : Config q) = .lend := by
    unfold read
    simp
  unfold step
  rw [hr, hδ]

theorem set_at (pre post : List (Fin 2)) (a w : Fin 2) :
    (pre ++ a :: post).set pre.length w = pre ++ w :: post := by
  induction pre with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem stepR_at {q : Nat} (M : Machine q) (s q' : Fin q) (pre post : List (Fin 2)) (a w : Fin 2)
    (hδ : M.δ s (.work a) = some (q', .work w, .R)) :
    step M (⟨s, pre.length + 1, pre ++ a :: post⟩ : Config q) =
      some ⟨q', pre.length + 2, pre ++ w :: post⟩ := by
  rw [step_wR M s q' (pre.length + 1) (pre ++ a :: post) a w (by omega) (by simp)
    (by simp) hδ]
  simp [set_at]

theorem stepL_at {q : Nat} (M : Machine q) (s q' : Fin q) (pre post : List (Fin 2)) (a w : Fin 2)
    (hδ : M.δ s (.work a) = some (q', .work w, .L)) :
    step M (⟨s, pre.length + 1, pre ++ a :: post⟩ : Config q) =
      some ⟨q', pre.length, pre ++ w :: post⟩ := by
  rw [step_wL M s q' (pre.length + 1) (pre ++ a :: post) a w (by omega) (by simp) hδ]
  simp [set_at]


theorem set_self' (tp : List (Fin 2)) (i : Nat) (a : Fin 2) (h : tp[i]? = some a) :
    tp.set i a = tp := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  simp

/-! ## Sweeps over blocks -/
theorem sweepR {q : Nat} (M : Machine q) (s : Fin q) (a b : Fin 2)
    (hδ : M.δ s (.work a) = some (s, .work b, .R)) :
    ∀ (m : Nat) (pre post : List (Fin 2)) (h : Nat) (tp tp' : List (Fin 2)) (h' : Nat),
      h = pre.length + 1 → tp = pre ++ List.replicate m a ++ post →
      h' = pre.length + m + 1 → tp' = pre ++ List.replicate m b ++ post →
      run M m (⟨s, h, tp⟩ : Config q) = some ⟨s, h', tp'⟩ := by
  intro m
  induction m with
  | zero =>
    intro pre post h tp tp' h' hh htp hh' htp'
    subst hh htp hh' htp'
    simp [run]
  | succ m ih =>
    intro pre post h tp tp' h' hh htp hh' htp'
    have htp2 : tp = pre ++ a :: (List.replicate m a ++ post) := by
      rw [htp]; simp [List.replicate_succ]
    subst hh htp2
    have e1 := stepR_at M s s pre (List.replicate m a ++ post) a b hδ
    have e2 := ih (pre ++ [b]) post (pre.length + 2) (pre ++ b :: (List.replicate m a ++ post))
      tp' h' (by simp) (by simp) (by simp; omega) (by rw [htp']; simp [List.replicate_succ])
    exact run_chain M (run_one M _ _ e1) e2 (by omega)

theorem sweepL {q : Nat} (M : Machine q) (s : Fin q) (a b : Fin 2)
    (hδ : M.δ s (.work a) = some (s, .work b, .L)) :
    ∀ (m : Nat) (pre post : List (Fin 2)) (h : Nat) (tp tp' : List (Fin 2)) (h' : Nat),
      h = pre.length + m → tp = pre ++ List.replicate m a ++ post →
      h' = pre.length → tp' = pre ++ List.replicate m b ++ post →
      run M m (⟨s, h, tp⟩ : Config q) = some ⟨s, h', tp'⟩ := by
  intro m
  induction m with
  | zero =>
    intro pre post h tp tp' h' hh htp hh' htp'
    subst hh htp hh' htp'
    simp [run]
  | succ m ih =>
    intro pre post h tp tp' h' hh htp hh' htp'
    have htp2 : tp = (pre ++ List.replicate m a) ++ a :: post := by
      rw [htp]; simp [List.replicate_succ']
    have hh2 : h = (pre ++ List.replicate m a).length + 1 := by simp; omega
    subst hh2 htp2
    have e1 := stepL_at M s s (pre ++ List.replicate m a) post a b hδ
    have e2 := ih pre (b :: post) (pre ++ List.replicate m a).length
      ((pre ++ List.replicate m a) ++ b :: post) tp' h' (by simp) (by simp) hh'
      (by rw [htp']; simp [List.replicate_succ'])
    exact run_chain M (run_one M _ _ e1) e2 (by omega)

/-- Passive right pass over an arbitrary tape. -/
theorem passR {q : Nat} (M : Machine q) (s : Fin q)
    (hδ : ∀ a : Fin 2, M.δ s (.work a) = some (s, .work a, .R)) :
    ∀ (n : Nat) (tp : List (Fin 2)) (h : Nat), h + n = tp.length + 1 → 1 ≤ h →
      run M n (⟨s, h, tp⟩ : Config q) = some ⟨s, tp.length + 1, tp⟩ := by
  intro n
  induction n with
  | zero =>
    intro tp h hn h1
    have : h = tp.length + 1 := by omega
    subst this
    simp [run]
  | succ n ih =>
    intro tp h hn h1
    have hlt : h - 1 < tp.length := by omega
    have hget : tp[h-1]? = some tp[h-1] := List.getElem?_eq_getElem hlt
    have e1 := step_wR M s s h tp tp[h-1] tp[h-1] h1 (by omega) hget (hδ _)
    rw [set_self' tp (h-1) _ hget] at e1
    exact run_chain M (run_one M _ _ e1) (ih tp (h+1) (by omega) (by omega)) (by omega)

/-- Passive left pass over an arbitrary tape. -/
theorem passL {q : Nat} (M : Machine q) (s : Fin q)
    (hδ : ∀ a : Fin 2, M.δ s (.work a) = some (s, .work a, .L)) :
    ∀ (n : Nat) (tp : List (Fin 2)), n ≤ tp.length →
      run M n (⟨s, n, tp⟩ : Config q) = some ⟨s, 0, tp⟩ := by
  intro n
  induction n with
  | zero => intro tp _; simp [run]
  | succ n ih =>
    intro tp hn
    have hlt : n < tp.length := by omega
    have hget : tp[n]? = some tp[n] := List.getElem?_eq_getElem hlt
    have e1 := step_wL M s s (n+1) tp tp[n] tp[n] (by omega) (by simpa using hget) (hδ _)
    simp only [Nat.add_sub_cancel] at e1
    rw [set_self' tp n _ hget] at e1
    exact run_chain M (run_one M _ _ e1) (ih tp (by omega)) (by omega)


/-! ## Equation-style wrappers of the step lemmas -/
theorem stepR_at' {q : Nat} (M : Machine q) (s q' : Fin q) (pre post : List (Fin 2)) (a w : Fin 2)
    (h h' : Nat) (tp tp' : List (Fin 2)) (hh : h = pre.length + 1) (htp : tp = pre ++ a :: post)
    (hh' : h' = pre.length + 2) (htp' : tp' = pre ++ w :: post)
    (hδ : M.δ s (.work a) = some (q', .work w, .R)) :
    run M 1 (⟨s, h, tp⟩ : Config q) = some ⟨q', h', tp'⟩ := by
  subst hh htp hh' htp'
  exact run_one M _ _ (stepR_at M s q' pre post a w hδ)

theorem stepL_at' {q : Nat} (M : Machine q) (s q' : Fin q) (pre post : List (Fin 2)) (a w : Fin 2)
    (h h' : Nat) (tp tp' : List (Fin 2)) (hh : h = pre.length + 1) (htp : tp = pre ++ a :: post)
    (hh' : h' = pre.length) (htp' : tp' = pre ++ w :: post)
    (hδ : M.δ s (.work a) = some (q', .work w, .L)) :
    run M 1 (⟨s, h, tp⟩ : Config q) = some ⟨q', h', tp'⟩ := by
  subst hh htp hh' htp'
  exact run_one M _ _ (stepL_at M s q' pre post a w hδ)

theorem stepRend' {q : Nat} (M : Machine q) (s q' : Fin q) (tp : List (Fin 2)) (h h' : Nat)
    (hh : h = tp.length + 1) (hh' : h' = tp.length)
    (hδ : M.δ s .rend = some (q', .rend, .L)) :
    run M 1 (⟨s, h, tp⟩ : Config q) = some ⟨q', h', tp⟩ := by
  subst hh hh'
  exact run_one M _ _ (step_rendL M s q' tp hδ)


theorem step_rend_none {q : Nat} (M : Machine q) (s : Fin q) (tp : List (Fin 2))
    (hδ : M.δ s .rend = none) : step M (⟨s, tp.length + 1, tp⟩ : Config q) = none := by
  have hr : read (⟨s, tp.length + 1, tp⟩ : Config q) = .rend := by
    unfold read
    simp
  unfold step
  rw [hr, hδ]

end DLBAParity.Champ
