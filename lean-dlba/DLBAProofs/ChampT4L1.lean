import DLBAProofs.ChampStab

/-! T4 on a tape of `L` cells (generalised from the case L = n of `StabT4`). -/
namespace ChampStab
/-- `1 ≤ L` as an instance argument (threaded implicitly through the T4 lemmas). -/
class PosL (L : Nat) : Prop where
  pos : 1 ≤ L
end ChampStab
/-! T4 — Lemma 1: graph structure of the step map on V' (RC machines). -/
namespace ChampStab
open DLBAParity DP017
variable {L : Nat} [PosL L]

theorem cnt_mono_pred (f g : Nat → Bool) (h : ∀ k, f k = true → g k = true) :
    ∀ N, cnt f N ≤ cnt g N := by
  intro N; induction N with
  | zero => simp [cnt]
  | succ N ih =>
    simp only [cnt]; have := h N
    cases hf : f N <;> cases hg : g N <;> simp_all <;> omega

theorem cnt_single (k : Nat) : ∀ m, cnt (fun x => decide (x = k)) m = if k < m then 1 else 0 := by
  intro m; induction m with
  | zero => simp [cnt]
  | succ m ih =>
    simp only [cnt, ih]
    by_cases h1 : k < m
    · have : m ≠ k := by omega
      simp [h1, this]; omega
    · by_cases h2 : m = k
      · subst h2; simp
      · have : ¬ k < m + 1 := by omega
        simp [h1, h2, this]

/-! ### L1.0 -/
def isRst {q : Nat} (M : Machine q) (s : Nat) : Prop := pr (sigR M) s = 2 ∧ pr (sigL M) s = 0
def isLst {q : Nat} (M : Machine q) (s : Nat) : Prop := pr (sigR M) s = 0 ∧ pr (sigL M) s = 2

instance {q : Nat} (M : Machine q) (s : Nat) : Decidable (isRst M s) := by unfold isRst; infer_instance
instance {q : Nat} (M : Machine q) (s : Nat) : Decidable (isLst M s) := by unfold isLst; infer_instance

theorem rst_not_lst {q : Nat} (M : Machine q) (s : Nat) : ¬ (isRst M s ∧ isLst M s) := by
  rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; omega

/-! ### H0: uniqueness of the entry with a given signature -/
theorem resR_inj {n : Nat} (M : Machine n) (hb : Balanced M) (e e' k : Nat)
    (he : e < 2 * n) (he' : e' < 2 * n) (h1 : resR M e = some k) (h2 : resR M e' = some k) : e = e' := by
  classical
  apply Classical.byContradiction; intro hne
  let r' : Nat → Option Nat := fun x => if x = e' then none else resR M x
  have hA : nR M ≤ cnt (fun x => (r' x).isSome) (2 * n) := by
    apply cnt_image
    intro k' _ hk'
    simp only [sigR, decide_eq_true_eq] at hk'
    obtain ⟨x, hx, hrx⟩ := hk'
    by_cases hxe : x = e'
    · subst hxe; rw [h2] at hrx; cases hrx
      exact ⟨e, he, by simp [r', hne, h1]⟩
    · exact ⟨x, hx, by simp [r', hxe, hrx]⟩
  have hB : nL M ≤ cnt (fun e => (resL M e).isSome) (2 * n) :=
    cnt_image _ _ _ _ (fun k _ hk => by simpa [sigL] using hk)
  have hd : ∀ x, ¬ ((r' x).isSome = true ∧ decide (x = e') = true) := by
    intro x ⟨h, h'⟩; simp at h'; subst h'; simp [r'] at h
  have h3 := cnt_or _ _ hd (2 * n)
  have h4 := cnt_single e' (2 * n)
  rw [if_pos he'] at h4
  have h5 : cnt (fun x => (r' x).isSome || decide (x = e')) (2 * n) ≤
      cnt (fun e => (resR M e).isSome) (2 * n) := by
    apply cnt_mono_pred; intro x hx
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
    rcases hx with hx | hx
    · by_cases hxe : x = e' <;> simp_all [r']
    · subst hx; simp [h2]
  have h6 := cnt_or _ _ (resR_resL M) (2 * n)
  have h7 := cnt_le (fun e => (resR M e).isSome || (resL M e).isSome) (2 * n)
  obtain ⟨ha, hb'⟩ := hb
  omega

theorem resL_inj {n : Nat} (M : Machine n) (hb : Balanced M) (e e' k : Nat)
    (he : e < 2 * n) (he' : e' < 2 * n) (h1 : resL M e = some k) (h2 : resL M e' = some k) : e = e' := by
  classical
  apply Classical.byContradiction; intro hne
  let r' : Nat → Option Nat := fun x => if x = e' then none else resL M x
  have hA : nL M ≤ cnt (fun x => (r' x).isSome) (2 * n) := by
    apply cnt_image
    intro k' _ hk'
    simp only [sigL, decide_eq_true_eq] at hk'
    obtain ⟨x, hx, hrx⟩ := hk'
    by_cases hxe : x = e'
    · subst hxe; rw [h2] at hrx; cases hrx
      exact ⟨e, he, by simp [r', hne, h1]⟩
    · exact ⟨x, hx, by simp [r', hxe, hrx]⟩
  have hB : nR M ≤ cnt (fun e => (resR M e).isSome) (2 * n) :=
    cnt_image _ _ _ _ (fun k _ hk => by simpa [sigR] using hk)
  have hd : ∀ x, ¬ ((r' x).isSome = true ∧ decide (x = e') = true) := by
    intro x ⟨h, h'⟩; simp at h'; subst h'; simp [r'] at h
  have h3 := cnt_or _ _ hd (2 * n)
  have h4 := cnt_single e' (2 * n)
  rw [if_pos he'] at h4
  have h5 : cnt (fun x => (r' x).isSome || decide (x = e')) (2 * n) ≤
      cnt (fun e => (resL M e).isSome) (2 * n) := by
    apply cnt_mono_pred; intro x hx
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hx
    rcases hx with hx | hx
    · by_cases hxe : x = e' <;> simp_all [r']
    · subst hx; simp [h2]
  have h6 := cnt_or _ _ (resR_resL M) (2 * n)
  have h7 := cnt_le (fun e => (resR M e).isSome || (resL M e).isSome) (2 * n)
  obtain ⟨ha, hb'⟩ := hb
  omega

end ChampStab

/-! T4 — Lemma 1 (L1.1–L1.4): signatures, uniqueness, kinds of moves, V', closure. -/
namespace ChampStab
open DLBAParity DP017
variable {L : Nat} [PosL L]

theorem idx_split {n : Nat} (e : Nat) (he : e < 2 * n) :
    ∃ (p : Fin n) (b : Fin 2), e = 2 * p.val + b.val :=
  ⟨⟨e / 2, by omega⟩, ⟨e % 2, by omega⟩, by simp; omega⟩

theorem sig_entry_R {n : Nat} (M : Machine n) (k : Nat) (h : sigR M k = true) :
    ∃ (p : Fin n) (b : Fin 2) (q' : Fin n) (w : Fin 2),
      M.δ p (.work b) = some (q', .work w, .R) ∧ k = 2 * q'.val + w.val := by
  simp only [sigR, decide_eq_true_eq] at h
  obtain ⟨e, he, hr⟩ := h
  obtain ⟨p, b, rfl⟩ := idx_split e he
  rw [resR_eq] at hr
  obtain ⟨q', w, hδ, hk⟩ := rawR_some _ _ hr
  exact ⟨p, b, q', w, hδ, hk⟩

theorem sig_entry_L {n : Nat} (M : Machine n) (k : Nat) (h : sigL M k = true) :
    ∃ (p : Fin n) (b : Fin 2) (q' : Fin n) (w : Fin 2),
      M.δ p (.work b) = some (q', .work w, .L) ∧ k = 2 * q'.val + w.val := by
  simp only [sigL, decide_eq_true_eq] at h
  obtain ⟨e, he, hr⟩ := h
  obtain ⟨p, b, rfl⟩ := idx_split e he
  rw [resL_eq] at hr
  obtain ⟨q', w, hδ, hk⟩ := rawL_some _ _ hr
  exact ⟨p, b, q', w, hδ, hk⟩

theorem pr_two (f : Nat → Bool) (s : Nat) (h : pr f s = 2) (w : Nat) (hw : w < 2) :
    f (2 * s + w) = true := by
  unfold pr b2n at h
  rcases (by omega : w = 0 ∨ w = 1) with e | e <;> subst e <;>
    (revert h; cases f (2 * s) <;> cases f (2 * s + 1) <;> simp)

theorem pr_zero (f : Nat → Bool) (s : Nat) (h : pr f s = 0) (w : Nat) (hw : w < 2) :
    f (2 * s + w) = false := by
  unfold pr b2n at h
  rcases (by omega : w = 0 ∨ w = 1) with e | e <;> subst e <;>
    (revert h; cases f (2 * s) <;> cases f (2 * s + 1) <;> simp)

theorem fin2_eq_of {n : Nat} (q q' : Fin n) (w w' : Fin 2)
    (h : 2 * q.val + w.val = 2 * q'.val + w'.val) : q = q' ∧ w = w' := by
  have := w.isLt; have := w'.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-! ### L1.1 -/
theorem sig_exists_R {n : Nat} (M : Machine n) (s : Fin n) (hs : isRst M s.val) (w : Fin 2) :
    ∃ (p : Fin n) (b : Fin 2), M.δ p (.work b) = some (s, .work w, .R) := by
  obtain ⟨p, b, q', w', hδ, hk⟩ := sig_entry_R M _ (pr_two _ _ hs.1 w.val w.isLt)
  obtain ⟨rfl, rfl⟩ := fin2_eq_of _ _ _ _ hk.symm
  exact ⟨p, b, hδ⟩

theorem sig_exists_L {n : Nat} (M : Machine n) (s : Fin n) (hs : isLst M s.val) (w : Fin 2) :
    ∃ (p : Fin n) (b : Fin 2), M.δ p (.work b) = some (s, .work w, .L) := by
  obtain ⟨p, b, q', w', hδ, hk⟩ := sig_entry_L M _ (pr_two _ _ hs.2 w.val w.isLt)
  obtain ⟨rfl, rfl⟩ := fin2_eq_of _ _ _ _ hk.symm
  exact ⟨p, b, hδ⟩

/-! ### L1.2 -/
theorem entry_unique_R {n : Nat} (M : Machine n) (hb : Balanced M) (p p' : Fin n) (b b' : Fin 2)
    (s : Fin n) (w : Fin 2)
    (h1 : M.δ p (.work b) = some (s, .work w, .R)) (h2 : M.δ p' (.work b') = some (s, .work w, .R)) :
    p = p' ∧ b = b' := by
  have := resR_inj M hb _ _ _ (by have := p.isLt; have := b.isLt; omega)
    (by have := p'.isLt; have := b'.isLt; omega) (resR_of M p b s w h1) (resR_of M p' b' s w h2)
  exact fin2_eq_of _ _ _ _ this

theorem entry_unique_L {n : Nat} (M : Machine n) (hb : Balanced M) (p p' : Fin n) (b b' : Fin 2)
    (s : Fin n) (w : Fin 2)
    (h1 : M.δ p (.work b) = some (s, .work w, .L)) (h2 : M.δ p' (.work b') = some (s, .work w, .L)) :
    p = p' ∧ b = b' := by
  have := resL_inj M hb _ _ _ (by have := p.isLt; have := b.isLt; omega)
    (by have := p'.isLt; have := b'.isLt; omega) (resL_of M p b s w h1) (resL_of M p' b' s w h2)
  exact fin2_eq_of _ _ _ _ this

/-! ### L1.3 -/
def RC {n : Nat} (M : Machine n) : Prop := Balanced M ∧ ∀ s, s < n → Pure M s

theorem pure_cases {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (s : Fin n) :
    isRst M s.val ∨ isLst M s.val := hp s.val s.isLt

theorem rst_of_entry {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (p : Fin n) (b : Fin 2)
    (s : Fin n) (w : Fin 2) (h : M.δ p (.work b) = some (s, .work w, .R)) : isRst M s.val := by
  have := pr_pos _ _ _ w.isLt (sigR_of M p b s w h)
  rcases pure_cases M hp s with h' | h'
  · exact h'
  · unfold isLst at h'; omega

theorem lst_of_entry {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (p : Fin n) (b : Fin 2)
    (s : Fin n) (w : Fin 2) (h : M.δ p (.work b) = some (s, .work w, .L)) : isLst M s.val := by
  have := pr_pos _ _ _ w.isLt (sigL_of M p b s w h)
  rcases pure_cases M hp s with h' | h'
  · unfold isRst at h'; omega
  · exact h'

theorem into_Rst {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (c d : Config n) (b : Fin 2)
    (h0 : c.head ≠ 0) (hb : c.tape[c.head - 1]? = some b) (hs : step M c = some d)
    (hd : d.head = c.head + 1) : isRst M d.state.val := by
  obtain ⟨w, hδ⟩ := step_R_full M c d b h0 hb hs hd
  exact rst_of_entry M hp _ _ _ _ hδ

theorem into_Lst {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (c d : Config n) (b : Fin 2)
    (h0 : c.head ≠ 0) (hb : c.tape[c.head - 1]? = some b) (hs : step M c = some d)
    (hd : d.head + 1 = c.head) : isLst M d.state.val := by
  obtain ⟨w, hδ⟩ := step_L_full M c d b h0 hb hs hd
  exact lst_of_entry M hp _ _ _ _ hδ

/-! ### L1.4 -/
def InV {n : Nat} (M : Machine n) (L : Nat) (c : Config n) : Prop :=
  c.tape.length = L ∧
  ((1 ≤ c.head ∧ c.head ≤ L) ∨ (c.head = 0 ∧ isLst M c.state.val) ∨ (c.head = L + 1 ∧ isRst M c.state.val))

theorem step_closed {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (c d : Config n)
    (hc : InV M L c) (hs : step M c = some d) : InV M L d := by
  obtain ⟨hlen, hcase⟩ := hc
  have hvalid := step_valid M L c d ⟨hlen, by omega⟩ hs
  refine ⟨hvalid.1, ?_⟩
  have hmv := step_moves M c d hs
  have hsn := c.state.isLt
  have hL1 : 1 ≤ L := PosL.pos
  by_cases h0 : c.head = 0
  · left; omega
  by_cases hn1 : c.head = L + 1
  · left; omega
  obtain ⟨b, hb⟩ := exists_get c.tape (c.head - 1) (by omega)
  rcases hmv with hR | hL
  · by_cases hdn : d.head = L + 1
    · right; right; exact ⟨hdn, into_Rst M hp c d b h0 hb hs hR⟩
    · left; omega
  · by_cases hd0 : d.head = 0
    · right; left; exact ⟨hd0, into_Lst M hp c d b h0 hb hs hL.symm⟩
    · left; omega

end ChampStab

/-! T4 — list counting: pigeonhole, all tapes, first difference, sum_v2. -/
namespace ChampStab
open DLBAParity DP017
variable {L : Nat} [PosL L]

theorem nodup_len_le {α : Type} [DecidableEq α] : ∀ (l1 l2 : List α), l1.Nodup → (∀ x ∈ l1, x ∈ l2) →
    l1.length ≤ l2.length
  | [], _, _, _ => by simp
  | a :: l, l2, hn, hs => by
    rw [List.nodup_cons] at hn
    have ha : a ∈ l2 := hs a (by simp)
    have ih := nodup_len_le l (l2.erase a) hn.2 (fun x hx => by
      have hxa : x ≠ a := fun e => hn.1 (e ▸ hx)
      exact (List.mem_erase_of_ne hxa).2 (hs x (by simp [hx])))
    have := List.length_erase_of_mem ha
    have : 0 < l2.length := List.length_pos_of_mem ha
    simp; omega

theorem nodup_map_on {α β : Type} (f : α → β) : ∀ (l : List α), l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
  intro l hn hf
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun ha hb hab e => hab (hf _ ha _ hb e)) hn

/-- All tapes of length `m`. -/
def allTapes : Nat → List (List (Fin 2))
  | 0 => [[]]
  | m + 1 => (allTapes m).map (List.cons 0) ++ (allTapes m).map (List.cons 1)

theorem allTapes_len : ∀ m, (allTapes m).length = 2 ^ m
  | 0 => rfl
  | m + 1 => by simp [allTapes, allTapes_len m]; omega

theorem mem_allTapes : ∀ (l : List (Fin 2)), l ∈ allTapes l.length
  | [] => by simp [allTapes]
  | a :: l => by
    simp only [allTapes, List.length_cons, List.mem_append, List.mem_map]
    have := mem_allTapes l
    rcases (by omega : a.val = 0 ∨ a.val = 1) with h | h
    · left; exact ⟨l, this, by congr; exact Fin.ext h.symm⟩
    · right; exact ⟨l, this, by congr; exact Fin.ext h.symm⟩

theorem mem_allTapes' (m : Nat) (l : List (Fin 2)) (h : l.length = m) : l ∈ allTapes m := by
  subst h; exact mem_allTapes l

theorem len_of_mem_allTapes : ∀ (m : Nat) (τ : List (Fin 2)), τ ∈ allTapes m → τ.length = m
  | 0, τ, h => by simp [allTapes] at h; subst h; rfl
  | m + 1, τ, h => by
    simp only [allTapes, List.mem_append, List.mem_map] at h
    rcases h with ⟨τ', h', rfl⟩ | ⟨τ', h', rfl⟩ <;> simp [len_of_mem_allTapes m τ' h']

theorem allTapes_nodup : ∀ m, (allTapes m).Nodup
  | 0 => by simp [allTapes]
  | m + 1 => by
    simp only [allTapes]
    rw [List.nodup_append]
    refine ⟨nodup_map_on _ _ (allTapes_nodup m) (by intro x _ y _ h; simpa using h),
      nodup_map_on _ _ (allTapes_nodup m) (by intro x _ y _ h; simpa using h), ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    obtain ⟨x, _, rfl⟩ := ha; obtain ⟨y, _, rfl⟩ := hb
    simp

/-- index of the first difference of two tapes (0 if none). -/
def fd : List (Fin 2) → List (Fin 2) → Nat
  | a :: l, b :: m => if a = b then fd l m + 1 else 0
  | _, _ => 0

def gv (e τ : List (Fin 2)) : Nat := if τ = e then 0 else 2 * fd τ e + 2
def gc (e τ : List (Fin 2)) : Nat := if τ = e then 0 else 1

theorem sum_map_append {α : Type} (f : α → Nat) (l1 l2 : List α) :
    ((l1 ++ l2).map f).sum = (l1.map f).sum + (l2.map f).sum := by
  induction l1 with
  | nil => simp
  | cons a l ih => simp [ih]; omega

theorem sum_map_add {α : Type} (f g : α → Nat) (l : List α) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; omega

theorem sum_map_const {α : Type} (c : Nat) (l : List α) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_mul]; omega

theorem sum_map_congr {α : Type} (f g : α → Nat) (l : List α) (h : ∀ x ∈ l, f x = g x) :
    (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

/-- number of tapes other than `e`: `2^m - 1`. -/
theorem sum_gc : ∀ (e : List (Fin 2)), ((allTapes e.length).map (gc e)).sum + 1 = 2 ^ e.length
  | [] => by simp [allTapes, gc]
  | a :: e => by
    have ih := sum_gc e
    have hlen := allTapes_len e.length
    simp only [List.length_cons, allTapes, List.map_append, List.map_map]
    rw [List.sum_append]
    have h0 : ∀ (b : Fin 2), ((allTapes e.length).map (gc (a :: e) ∘ List.cons b)).sum =
        if b = a then ((allTapes e.length).map (gc e)).sum else 2 ^ e.length := by
      intro b
      split
      · subst b; apply sum_map_congr; intro x _; simp [gc]
      · rename_i hba
        rw [sum_map_congr _ (fun _ => 1) _ (fun x _ => by
          simp only [Function.comp, gc, List.cons.injEq]; rw [if_neg (fun h => hba h.1)])]
        rw [sum_map_const, hlen]; omega
    rw [h0 0, h0 1]
    rcases (by omega : a.val = 0 ∨ a.val = 1) with h | h
    · have e0 : (0 : Fin 2) = a := Fin.ext h.symm
      have e1 : ¬ (1 : Fin 2) = a := fun e => by rw [← e] at h; simp at h
      simp only [e0, e1, if_true, if_false]; rw [Nat.pow_succ]; omega
    · have e0 : ¬ (0 : Fin 2) = a := fun e => by rw [← e] at h; simp at h
      have e1 : (1 : Fin 2) = a := Fin.ext h.symm
      simp only [e0, e1, if_true, if_false]; rw [Nat.pow_succ]; omega

/-- **sum_v2** (H3): `Σ_{τ ≠ e} (2 fd(τ,e) + 2) + 2m + 4 = 4·2^m`. -/
theorem sum_v2 : ∀ (e : List (Fin 2)),
    ((allTapes e.length).map (gv e)).sum + 2 * e.length + 4 = 4 * 2 ^ e.length
  | [] => by simp [allTapes, gv]
  | a :: e => by
    have ih := sum_v2 e
    have hc := sum_gc e
    have hlen := allTapes_len e.length
    simp only [List.length_cons, allTapes, List.map_append, List.map_map]
    rw [List.sum_append]
    have h0 : ∀ (b : Fin 2), ((allTapes e.length).map (gv (a :: e) ∘ List.cons b)).sum =
        if b = a then ((allTapes e.length).map (gv e)).sum + 2 * ((allTapes e.length).map (gc e)).sum
        else 2 * 2 ^ e.length := by
      intro b
      split
      · subst b
        have : ∀ l : List (List (Fin 2)), 2 * (l.map (gc e)).sum = (l.map (fun x => 2 * gc e x)).sum := by
          intro l; induction l with
          | nil => simp
          | cons x l ih => simp [ih]; omega
        rw [this, ← sum_map_add]; apply sum_map_congr; intro x _
        simp only [Function.comp, gv, gc, List.cons.injEq, true_and, fd, if_true]
        split <;> omega
      · rename_i hba
        rw [sum_map_congr _ (fun _ => 2) _ (fun x _ => by
          simp only [Function.comp, gv, fd, List.cons.injEq]
          rw [if_neg (fun h => hba h.1), if_neg hba])]
        rw [sum_map_const, hlen]; omega
    rw [h0 0, h0 1]
    rcases (by omega : a.val = 0 ∨ a.val = 1) with h | h
    · have e0 : (0 : Fin 2) = a := Fin.ext h.symm
      have e1 : ¬ (1 : Fin 2) = a := fun e => by rw [← e] at h; simp at h
      simp only [e0, e1, if_true, if_false]; rw [Nat.pow_succ]; omega
    · have e0 : ¬ (0 : Fin 2) = a := fun e => by rw [← e] at h; simp at h
      have e1 : (1 : Fin 2) = a := Fin.ext h.symm
      simp only [e0, e1, if_true, if_false]; rw [Nat.pow_succ]; omega

end ChampStab

/-! T4 — L2/L3: predecessors inside V', uniqueness; size of V'. -/
namespace ChampStab
open DLBAParity DP017
variable {L : Nat} [PosL L]

theorem tape_reset (l : List (Fin 2)) (i : Nat) (b w : Fin 2) (h : l[i]? = some b) :
    (l.set i w).set i b = l := by
  apply List.ext_getElem?; intro j
  simp only [List.getElem?_set, List.length_set]
  by_cases hij : i = j
  · subst hij
    have : i < l.length := by
      rcases Nat.lt_or_ge i l.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at h; cases h
    simp [this]; rw [List.getElem?_eq_getElem this] at h; exact (Option.some.inj h).symm
  · simp [hij]

theorem set_self (l : List (Fin 2)) (i : Nat) (w : Fin 2) (h : l[i]? = some w) : l.set i w = l := by
  apply List.ext_getElem?; intro j
  simp only [List.getElem?_set]
  by_cases hij : i = j
  · subst hij
    have : i < l.length := by
      rcases Nat.lt_or_ge i l.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at h; cases h
    simp [this]; rw [List.getElem?_eq_getElem this] at h; exact (Option.some.inj h).symm
  · simp [hij]

theorem get_set_self (l : List (Fin 2)) (i : Nat) (w : Fin 2) (h : i < l.length) : (l.set i w)[i]? = some w := by
  simp [List.getElem?_set, h]

theorem cfg_ext {n : Nat} (c : Config n) : c = ⟨c.state, c.head, c.tape⟩ := rfl

/-! ### L2: predecessors exist -/
theorem pred_exists_R {n : Nat} (M : Machine n) (y : Config n) (hy : InV M L y) (hr : isRst M y.state.val)
    (h2 : 2 ≤ y.head) (hn : y.head ≤ L + 1) :
    ∃ c, InV M L c ∧ step M c = some y ∧ c.head + 1 = y.head := by
  obtain ⟨w, hw⟩ := exists_get y.tape (y.head - 2) (by rw [hy.1]; omega)
  obtain ⟨p, b, hδ⟩ := sig_exists_R M y.state hr w
  have hlt : y.head - 2 < y.tape.length := by rw [hy.1]; omega
  refine ⟨⟨p, y.head - 1, y.tape.set (y.head - 2) b⟩, ⟨by simp [hy.1], Or.inl ⟨by simp; omega, by simp; omega⟩⟩, ?_, by simp; omega⟩
  have := step_of_R M ⟨p, y.head - 1, y.tape.set (y.head - 2) b⟩ b y.state w (by simp; omega)
    (by simp [hy.1]; omega) (by simp only; rw [show y.head - 1 - 1 = y.head - 2 by omega]; exact get_set_self _ _ _ hlt) hδ
  rw [this]; simp only
  rw [show y.head - 1 - 1 = y.head - 2 by omega, show y.head - 1 + 1 = y.head by omega]
  rw [tape_reset _ _ _ _ hw]

theorem pred_exists_L {n : Nat} (M : Machine n) (y : Config n) (hy : InV M L y) (hl : isLst M y.state.val)
    (hn : y.head + 1 ≤ L) :
    ∃ c, InV M L c ∧ step M c = some y ∧ c.head = y.head + 1 := by
  obtain ⟨w, hw⟩ := exists_get y.tape y.head (by rw [hy.1]; omega)
  obtain ⟨p, b, hδ⟩ := sig_exists_L M y.state hl w
  have hlt : y.head < y.tape.length := by rw [hy.1]; omega
  refine ⟨⟨p, y.head + 1, y.tape.set y.head b⟩, ⟨by simp [hy.1], Or.inl ⟨by simp, by simp; omega⟩⟩, ?_, rfl⟩
  have := step_of_L M ⟨p, y.head + 1, y.tape.set y.head b⟩ b y.state w (by simp)
    (by simp only [Nat.add_sub_cancel]; exact get_set_self _ _ _ hlt) hδ
  rw [this]; simp only [Nat.add_sub_cancel]
  rw [tape_reset _ _ _ _ hw]

/-- Interior configurations of an RC machine always step. -/
theorem interior_steps {n : Nat} (M : Machine n) (hb : Balanced M) (c : Config n)
    (hl : c.tape.length = L) (h1 : 1 ≤ c.head) (hn : c.head ≤ L) : ∃ d, step M c = some d := by
  obtain ⟨b, hbv⟩ := exists_get c.tape (c.head - 1) (by omega)
  have he := bal_entries M hb (2 * c.state.val + b.val) (by have := c.state.isLt; have := b.isLt; omega)
  rw [resR_eq, resL_eq] at he
  simp only [Bool.or_eq_true] at he
  rcases he with h | h
  · rcases hr : rawR (M.δ c.state (.work b)) with _ | r
    · rw [hr] at h; simp at h
    · obtain ⟨q', w, hδ, _⟩ := rawR_some _ r hr
      exact ⟨_, step_of_R M c b q' w (by omega) (by omega) hbv hδ⟩
  · rcases hr : rawL (M.δ c.state (.work b)) with _ | r
    · rw [hr] at h; simp at h
    · obtain ⟨q', w, hδ, _⟩ := rawL_some _ r hr
      exact ⟨_, step_of_L M c b q' w (by omega) hbv hδ⟩

/-! ### L3: uniqueness of interior predecessors -/
theorem pred_unique {n : Nat} (M : Machine n) (hb : Balanced M) (hp : ∀ s, s < n → Pure M s)
    (c c' y : Config n) (hc : InV M L c) (hc' : InV M L c') (h1 : step M c = some y) (h2 : step M c' = some y)
    (hi : 1 ≤ c.head ∧ c.head ≤ L) (hi' : 1 ≤ c'.head ∧ c'.head ≤ L) : c = c' := by
  obtain ⟨b, hbv⟩ := exists_get c.tape (c.head - 1) (by rw [hc.1]; omega)
  obtain ⟨b', hbv'⟩ := exists_get c'.tape (c'.head - 1) (by rw [hc'.1]; omega)
  have hm := step_moves M c y h1
  have hm' := step_moves M c' y h2
  have hl1 := hc.1; have hl2 := hc'.1
  rcases hm with hR | hL <;> rcases hm' with hR' | hL'
  · obtain ⟨w, hδ⟩ := step_R_full M c y b (by omega) hbv h1 hR
    obtain ⟨w', hδ'⟩ := step_R_full M c' y b' (by omega) hbv' h2 hR'
    have e1 := step_of_R M c b y.state w (by omega) (by omega) hbv hδ
    have e2 := step_of_R M c' b' y.state w' (by omega) (by omega) hbv' hδ'
    rw [h1] at e1; rw [h2] at e2
    replace e1 := Option.some.inj e1; replace e2 := Option.some.inj e2
    have hh : c.head = c'.head := by omega
    have hww : w = w' := by
      have t1 : y.tape = c.tape.set (c.head - 1) w := by rw [e1]
      have t2 : y.tape = c'.tape.set (c'.head - 1) w' := by rw [e2]
      have g1 := get_set_self c.tape (c.head - 1) w (by rw [hc.1]; omega)
      have g2 := get_set_self c'.tape (c'.head - 1) w' (by rw [hc'.1]; omega)
      rw [← t1] at g1; rw [← t2, ← hh] at g2; rw [g1] at g2; exact Option.some.inj g2
    subst hww
    obtain ⟨hs, hbb⟩ := entry_unique_R M hb _ _ _ _ _ _ hδ hδ'
    subst hbb
    have t1 : c.tape = (y.tape).set (c.head - 1) b := by
      rw [e1]; simp only; rw [tape_reset _ _ _ _ hbv]
    have t2 : c'.tape = (y.tape).set (c'.head - 1) b := by
      rw [e2]; simp only; rw [tape_reset _ _ _ _ hbv']
    rw [cfg_ext c, cfg_ext c', hs, hh, t1, t2, hh]
  · have := into_Rst M hp c y b (by omega) hbv h1 hR
    have := into_Lst M hp c' y b' (by omega) hbv' h2 hL'.symm
    exact absurd ⟨‹isRst M y.state.val›, this⟩ (rst_not_lst M _)
  · have := into_Lst M hp c y b (by omega) hbv h1 hL.symm
    have := into_Rst M hp c' y b' (by omega) hbv' h2 hR'
    exact absurd ⟨this, ‹isLst M y.state.val›⟩ (rst_not_lst M _)
  · obtain ⟨w, hδ⟩ := step_L_full M c y b (by omega) hbv h1 hL.symm
    obtain ⟨w', hδ'⟩ := step_L_full M c' y b' (by omega) hbv' h2 hL'.symm
    have e1 := step_of_L M c b y.state w (by omega) hbv hδ
    have e2 := step_of_L M c' b' y.state w' (by omega) hbv' hδ'
    rw [h1] at e1; rw [h2] at e2
    replace e1 := Option.some.inj e1; replace e2 := Option.some.inj e2
    have hh : c.head = c'.head := by omega
    have hww : w = w' := by
      have t1 : y.tape = c.tape.set (c.head - 1) w := by rw [e1]
      have t2 : y.tape = c'.tape.set (c'.head - 1) w' := by rw [e2]
      have g1 := get_set_self c.tape (c.head - 1) w (by rw [hc.1]; omega)
      have g2 := get_set_self c'.tape (c'.head - 1) w' (by rw [hc'.1]; omega)
      rw [← t1] at g1; rw [← t2, ← hh] at g2; rw [g1] at g2; exact Option.some.inj g2
    subst hww
    obtain ⟨hs, hbb⟩ := entry_unique_L M hb _ _ _ _ _ _ hδ hδ'
    subst hbb
    have t1 : c.tape = (y.tape).set (c.head - 1) b := by
      rw [e1]; simp only; rw [tape_reset _ _ _ _ hbv]
    have t2 : c'.tape = (y.tape).set (c'.head - 1) b := by
      rw [e2]; simp only; rw [tape_reset _ _ _ _ hbv']
    rw [cfg_ext c, cfg_ext c', hs, hh, t1, t2, hh]

/-! ### L1.5: an explicit list containing V' (size n (n+1) 2^n) -/
def cellsOf {n : Nat} (M : Machine n) (L : Nat) (s : Fin n) : List Nat :=
  List.range' 1 L ++ (if isLst M s.val then [0] else [L + 1])

def allV {n : Nat} (M : Machine n) (L : Nat) : List (Config n) :=
  (List.finRange n).flatMap (fun s => (cellsOf M L s).flatMap (fun h => (allTapes L).map (fun τ => ⟨s, h, τ⟩)))

theorem allV_len {n : Nat} (M : Machine n) : (allV M L).length = n * ((L + 1) * 2 ^ L) := by
  unfold allV
  rw [List.length_flatMap]
  rw [sum_map_congr _ (fun _ => (L + 1) * 2 ^ L)]
  · rw [sum_map_const, List.length_finRange]
  · intro s _
    rw [List.length_flatMap, sum_map_congr _ (fun _ => 2 ^ L)]
    · rw [sum_map_const]; unfold cellsOf; split <;> simp
    · intro h _; simp [allTapes_len]

theorem mem_allV {n : Nat} (M : Machine n) (c : Config n) (hc : InV M L c) : c ∈ allV M L := by
  unfold allV
  simp only [List.mem_flatMap, List.mem_map]
  refine ⟨c.state, List.mem_finRange _, c.head, ?_, c.tape, mem_allTapes' L _ hc.1, rfl⟩
  unfold cellsOf
  rcases hc.2 with h | ⟨h0, hl⟩ | ⟨h1, hr⟩
  · simp [List.mem_range']; left; exact ⟨c.head - 1, by omega, by omega⟩
  · simp [hl, h0]
  · have : ¬ isLst M c.state.val := fun h => rst_not_lst M _ ⟨hr, h⟩
    simp [this, h1]

end ChampStab
