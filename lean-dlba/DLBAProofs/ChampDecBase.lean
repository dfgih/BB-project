import DLBAParity.Lemmas

/-!
# Dec base: reachability, generic step / walk lemmas.
All lemmas are about an arbitrary machine `M` with the named table entries, so they can be
reused for any machine that contains the fragment.
-/
namespace DLBAParity.Dec

/-- `c` reaches `c'` in some number of steps (no halting in between). -/
def Reach {q : Nat} (M : Machine q) (c c' : Config q) : Prop := ∃ k, run M k c = some c'

theorem Reach.refl {q : Nat} (M : Machine q) (c : Config q) : Reach M c c := ⟨0, rfl⟩

theorem Reach.trans {q : Nat} {M : Machine q} {a b c : Config q}
    (h1 : Reach M a b) (h2 : Reach M b c) : Reach M a c := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  exact ⟨k + l, by rw [run_add, hk, Option.bind_some, hl]⟩

theorem Reach.of_step {q : Nat} {M : Machine q} {a b : Config q} (h : step M a = some b) :
    Reach M a b := ⟨1, by show (step M a).bind (run M 0) = some b; rw [h]; rfl⟩

theorem Reach.step_trans {q : Nat} {M : Machine q} {a b c : Config q}
    (h : step M a = some b) (h2 : Reach M b c) : Reach M a c := (Reach.of_step h).trans h2

/-- Halting with the first work cell `b`, from a reachable halting configuration. -/
theorem work0_of_reach {q : Nat} {M : Machine q} {c c' : Config q} {b : Fin 2}
    (h : Reach M c c') (hs : step M c' = none) (h0 : c'.tape[0]? = some b) :
    HaltsWithWork0 M c b := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, c', hk, hs, h0⟩

theorem getElem?_mid (A B : List (Fin 2)) (a : Fin 2) : (A ++ a :: B)[A.length]? = some a := by
  simp

theorem set_mid (A B : List (Fin 2)) (a b : Fin 2) : (A ++ a :: B).set A.length b = A ++ b :: B := by
  simp

theorem read_mid {q : Nat} (s : Fin q) (A B : List (Fin 2)) (a : Fin 2) :
    read (⟨s, A.length + 1, A ++ a :: B⟩ : Config q) = .work a := by
  simp [read]

/-- A step on a work cell moving right. -/
theorem stepR {q : Nat} (M : Machine q) {s s' : Fin q} {a b : Fin 2} (A B : List (Fin 2))
    (hδ : M.δ s (.work a) = some (s', .work b, .R)) :
    step M ⟨s, A.length + 1, A ++ a :: B⟩ = some ⟨s', A.length + 2, A ++ b :: B⟩ := by
  simp only [step, read_mid, hδ, Nat.add_sub_cancel, set_mid]
  have : A.length + 1 ≤ (A ++ a :: B).length := by simp
  simp [this]

/-- A step on a work cell moving left. -/
theorem stepL {q : Nat} (M : Machine q) {s s' : Fin q} {a b : Fin 2} (A B : List (Fin 2))
    (hδ : M.δ s (.work a) = some (s', .work b, .L)) :
    step M ⟨s, A.length + 1, A ++ a :: B⟩ = some ⟨s', A.length, A ++ b :: B⟩ := by
  simp only [step, read_mid, hδ, Nat.add_sub_cancel, set_mid]
  simp

/-- A step on the left end marker moving right. -/
theorem stepLend {q : Nat} (M : Machine q) {s s' : Fin q} (T : List (Fin 2))
    (hδ : M.δ s .lend = some (s', .lend, .R)) :
    step M ⟨s, 0, T⟩ = some ⟨s', 1, T⟩ := by
  simp [step, read, hδ]

/-- Halting on the left end marker when the entry is undefined. -/
theorem stepLend_none {q : Nat} (M : Machine q) {s : Fin q} (T : List (Fin 2))
    (hδ : M.δ s .lend = none) : step M ⟨s, 0, T⟩ = none := by
  simp [step, read, hδ]

/-- Walk right over a block of `a`s, writing `b`s. -/
theorem walkR {q : Nat} (M : Machine q) {s : Fin q} {a b : Fin 2}
    (hδ : M.δ s (.work a) = some (s, .work b, .R)) :
    ∀ (k : Nat) (A B : List (Fin 2)),
      Reach M ⟨s, A.length + 1, A ++ List.replicate k a ++ B⟩
        ⟨s, A.length + 1 + k, A ++ List.replicate k b ++ B⟩ := by
  intro k
  induction k with
  | zero => intro A B; exact Reach.refl _ _
  | succ k ih =>
    intro A B
    have e1 : A ++ List.replicate (k + 1) a ++ B = A ++ a :: (List.replicate k a ++ B) := by
      simp [List.replicate_succ]
    have h1 := stepR M A (List.replicate k a ++ B) hδ
    have h2 := ih (A ++ [b]) B
    have e2 : (A ++ [b]).length + 1 = A.length + 2 := by simp
    have e3 : A ++ [b] ++ List.replicate k a ++ B = A ++ b :: (List.replicate k a ++ B) := by simp
    have e4 : A ++ [b] ++ List.replicate k b ++ B = A ++ List.replicate (k + 1) b ++ B := by
      simp [List.replicate_succ]
    have e5 : A.length + 2 + k = A.length + 1 + (k + 1) := by omega
    rw [e2, e3, e4, e5] at h2
    rw [e1]
    exact Reach.step_trans h1 h2

/-- Walk left over a block of `a`s, writing `b`s (head starts on the last cell of the block,
ends on the cell left of it). -/
theorem walkL {q : Nat} (M : Machine q) {s : Fin q} {a b : Fin 2}
    (hδ : M.δ s (.work a) = some (s, .work b, .L)) :
    ∀ (k : Nat) (A B : List (Fin 2)),
      Reach M ⟨s, A.length + k, A ++ List.replicate k a ++ B⟩
        ⟨s, A.length, A ++ List.replicate k b ++ B⟩ := by
  intro k
  induction k with
  | zero => intro A B; simpa using Reach.refl M _
  | succ k ih =>
    intro A B
    have e1 : A ++ List.replicate (k + 1) a ++ B = (A ++ List.replicate k a) ++ a :: B := by
      simp [List.replicate_succ']
    have h1 := stepL M (A ++ List.replicate k a) B hδ
    have e2 : (A ++ List.replicate k a).length + 1 = A.length + (k + 1) := by simp; omega
    have e3 : (A ++ List.replicate k a).length = A.length + k := by simp
    rw [e2, e3] at h1
    have h2 := ih A (b :: B)
    have e4 : A ++ List.replicate k a ++ b :: B = (A ++ List.replicate k a) ++ b :: B := by simp
    have e5 : A ++ List.replicate k b ++ b :: B = A ++ List.replicate (k + 1) b ++ B := by
      simp [List.replicate_succ']
    rw [e4, e5] at h2
    rw [e1]
    exact Reach.step_trans h1 h2

theorem Reach.cast {q : Nat} {M : Machine q} {s s' : Fin q} {h h' g g' : Nat}
    {T T' U U' : List (Fin 2)} (hr : Reach M ⟨s, h, T⟩ ⟨s', h', T'⟩)
    (e1 : h = g) (e2 : T = U) (e3 : h' = g') (e4 : T' = U') : Reach M ⟨s, g, U⟩ ⟨s', g', U'⟩ := by
  subst e1 e2 e3 e4; exact hr

/-- A step on the right end marker moving left. -/
theorem stepRend {q : Nat} (M : Machine q) {s s' : Fin q} (T : List (Fin 2))
    (hδ : M.δ s .rend = some (s', .rend, .L)) :
    step M ⟨s, T.length + 1, T⟩ = some ⟨s', T.length, T⟩ := by
  simp [step, read, hδ]

theorem walkL_any {q : Nat} (M : Machine q) {s : Fin q}
    (h0 : M.δ s (.work 0) = some (s, .work 0, .L)) (h1 : M.δ s (.work 1) = some (s, .work 1, .L))
    (T : List (Fin 2)) : ∀ h, h ≤ T.length → Reach M ⟨s, h, T⟩ ⟨s, 0, T⟩ := by
  intro h
  induction h with
  | zero => intro _; exact Reach.refl _ _
  | succ h ih =>
    intro hh
    have hlt : h < T.length := by omega
    have e : T = T.take h ++ T[h] :: T.drop (h + 1) := by simp
    have hl : (T.take h).length = h := by simp; omega
    have hs : step M ⟨s, h + 1, T⟩ = some ⟨s, h, T⟩ := by
      have hd : M.δ s (.work T[h]) = some (s, .work T[h], .L) := by
        rcases Fin.exists_fin_two.mp ⟨T[h], rfl⟩ with h' | h' <;> rw [h'] <;> assumption
      have := stepL M (T.take h) (T.drop (h + 1)) hd
      rw [hl, ← e] at this
      exact this
    exact Reach.step_trans hs (ih (by omega))

theorem walkR_any {q : Nat} (M : Machine q) {s : Fin q}
    (h0 : M.δ s (.work 0) = some (s, .work 0, .R)) (h1 : M.δ s (.work 1) = some (s, .work 1, .R))
    (T : List (Fin 2)) : ∀ k h, 1 ≤ h → h + k = T.length + 1 → Reach M ⟨s, h, T⟩ ⟨s, T.length + 1, T⟩ := by
  intro k
  induction k with
  | zero => intro h _ hk; rw [show h = T.length + 1 by omega]; exact Reach.refl _ _
  | succ k ih =>
    intro h h1' hk
    obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
    have hlt : g < T.length := by omega
    have e : T = T.take g ++ T[g] :: T.drop (g + 1) := by simp
    have hl : (T.take g).length = g := by simp; omega
    have hs : step M ⟨s, g + 1, T⟩ = some ⟨s, g + 2, T⟩ := by
      have hd : M.δ s (.work T[g]) = some (s, .work T[g], .R) := by
        rcases Fin.exists_fin_two.mp ⟨T[g], rfl⟩ with h' | h' <;> rw [h'] <;> assumption
      have := stepR M (T.take g) (T.drop (g + 1)) hd
      rw [hl, ← e] at this
      exact this
    exact Reach.step_trans hs (ih (g + 2) (by omega) (by omega))

/-- Reaching the failure state `F` on a cell of a non-empty tape. -/
def ReachF {q : Nat} (M : Machine q) (F : Fin q) (c : Config q) : Prop :=
  ∃ h T, Reach M c ⟨F, h, T⟩ ∧ h ≤ T.length ∧ 0 < T.length

theorem ReachF.pre {q : Nat} {M : Machine q} {F : Fin q} {c c' : Config q}
    (h : Reach M c c') (h' : ReachF M F c') : ReachF M F c := by
  obtain ⟨g, T, h1, h2, h3⟩ := h'
  exact ⟨g, T, h.trans h1, h2, h3⟩

/-- The output routine: from `Y` anywhere on a non-empty tape, walk to the left marker,
write `b` on the first work cell and halt in `Z`. -/
theorem output {q : Nat} (M : Machine q) {Y Y2 Z : Fin q} (b : Fin 2)
    (y0 : M.δ Y (.work 0) = some (Y, .work 0, .L)) (y1 : M.δ Y (.work 1) = some (Y, .work 1, .L))
    (yl : M.δ Y .lend = some (Y2, .lend, .R))
    (z0 : M.δ Y2 (.work 0) = some (Z, .work b, .L)) (z1 : M.δ Y2 (.work 1) = some (Z, .work b, .L))
    (zl : M.δ Z .lend = none)
    (h : Nat) (T : List (Fin 2)) (hh : h ≤ T.length) (hT : 0 < T.length) :
    HaltsWithWork0 M ⟨Y, h, T⟩ b := by
  obtain ⟨a, T', rfl⟩ : ∃ a T', T = a :: T' := by
    cases T with
    | nil => simp at hT
    | cons a T' => exact ⟨a, T', rfl⟩
  have r1 := walkL_any M y0 y1 (a :: T') h hh
  have s2 := stepLend M (a :: T') yl
  have hd : M.δ Y2 (.work a) = some (Z, .work b, .L) := by
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with h' | h' <;> rw [h'] <;> assumption
  have s3 := stepL M [] T' hd
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at s3
  refine work0_of_reach (r1.trans (Reach.step_trans s2 (Reach.of_step s3))) ?_ (by simp)
  exact stepLend_none M _ zl

end DLBAParity.Dec
