import DLBAProofs.ChampT4L1

/-! T4 — runs, unvisited configurations, the counting frame. -/
namespace ChampStab
open DLBAParity DP017
variable {L : Nat} [PosL L]

structure IsRun {n : Nat} (M : Machine n) (L : Nat) (cfg : Nat → Config n) (t : Nat) : Prop where
  step_ok : ∀ i, i < t → step M (cfg i) = some (cfg (i + 1))
  halt : step M (cfg t) = none
  inV : ∀ i, i ≤ t → InV M L (cfg i)
  norep : ∀ i j, i < j → j ≤ t → cfg i ≠ cfg j

theorem isRun_of {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (c0 : Config n) (t : Nat)
    (hv0 : InV M L c0) (hh : HaltsAt M c0 t) : IsRun M L (cfgOf M c0) t := by
  obtain ⟨h0, hstep, hstop, _, hnorep⟩ := run_facts M c0 L ⟨hv0.1, by rcases hv0.2 with h | h | h <;> omega⟩ t hh
  refine ⟨hstep, hstop, ?_, hnorep⟩
  intro i; induction i with
  | zero => intro _; rw [h0]; exact hv0
  | succ i ih => intro hi; exact step_closed M hp _ _ (ih (by omega)) (hstep i (by omega))

theorem run_succ' {n : Nat} (M : Machine n) (c x : Config n) (d : Nat) (hs : step M c = some x) :
    run M (d + 1) c = run M d x := by simp [run, hs]

theorem run_reach {n : Nat} (M : Machine n) (cfg : Nat → Config n) (t : Nat) (hr : IsRun M L cfg t) :
    ∀ k i, i + k = t → run M k (cfg i) = some (cfg t) := by
  intro k; induction k with
  | zero => intro i h; simp [run]; rw [← h]; rfl
  | succ k ih => intro i h; rw [run_succ' M _ _ _ (hr.step_ok i (by omega))]; exact ih (i + 1) (by omega)

theorem run_det {n : Nat} (M : Machine n) (x z z' : Config n) (a b : Nat)
    (h1 : run M a x = some z) (s1 : step M z = none) (h2 : run M b x = some z') (s2 : step M z' = none) :
    a = b ∧ z = z' := by
  have := haltsAt_unique M x a b ⟨z, h1, s1⟩ ⟨z', h2, s2⟩
  subst this; rw [h1] at h2; exact ⟨rfl, Option.some.inj h2⟩

/-- Configurations flowing into a sink other than the halting one are unvisited. -/
theorem unvis_of_sink {n : Nat} (M : Machine n) (cfg : Nat → Config n) (t : Nat) (hr : IsRun M L cfg t)
    (x z : Config n) (d : Nat) (h : run M d x = some z) (hz : step M z = none) (hne : z ≠ cfg t) :
    ∀ i, i ≤ t → cfg i ≠ x := by
  intro i hi e
  have h2 := run_reach M cfg t hr (t - i) i (by omega)
  rw [e] at h2
  exact hne (run_det M x z (cfg t) d (t - i) h hz h2 hr.halt).2

theorem len_filter_split {α : Type} (p : α → Bool) : ∀ (l : List α),
    l.length = (l.filter p).length + (l.filter (fun x => !p x)).length
  | [] => rfl
  | a :: l => by
    have := len_filter_split p l
    cases h : p a <;> simp [List.filter, h] <;> omega

/-- The frame: unvisited configurations of `V'` add to the run. -/
theorem frame {n : Nat} (M : Machine n) (cfg : Nat → Config n) (t : Nat) (hr : IsRun M L cfg t)
    (U W : List (Config n)) (hU : U.Nodup) (hin : ∀ x ∈ U, InV M L x)
    (hW : ∀ x ∈ U, ∀ i, i ≤ t → cfg i = x → x ∈ W) :
    t + 1 + U.length ≤ n * ((L + 1) * 2 ^ L) + W.length := by
  classical
  let vis : Config n → Bool := fun x => decide (∃ i, i ≤ t ∧ cfg i = x)
  have hsplit := len_filter_split vis U
  have hU1 : (U.filter vis).length ≤ W.length := by
    apply nodup_len_le _ _ (List.Sublist.nodup List.filter_sublist hU)
    intro x hx
    rw [List.mem_filter] at hx
    obtain ⟨hxU, hv⟩ := hx
    simp only [vis, decide_eq_true_eq] at hv
    obtain ⟨i, hi, e⟩ := hv
    exact hW x hxU i hi e
  let R := (List.range (t + 1)).map cfg
  have hR : R.Nodup := by
    apply nodup_map_on _ _ List.nodup_range
    intro i hi j hj e
    simp only [List.mem_range] at hi hj
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact absurd e (hr.norep i j h (by omega))
    · exact h
    · exact absurd e.symm (hr.norep j i h (by omega))
  have hRU : (R ++ U.filter (fun x => !vis x)).Nodup := by
    rw [List.nodup_append]
    refine ⟨hR, List.Sublist.nodup List.filter_sublist hU, ?_⟩
    intro a ha b hb e
    subst e
    simp only [R, List.mem_map, List.mem_range] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    rw [List.mem_filter] at hb
    simp only [vis, Bool.not_eq_true', decide_eq_false_iff_not] at hb
    exact hb.2 ⟨i, by omega, rfl⟩
  have hsub := nodup_len_le _ (allV M L) hRU (by
    intro x hx
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [R, List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact mem_allV M _ (hr.inV i (by omega))
    · exact mem_allV M _ (hin x (List.mem_filter.1 hx).1))
  rw [List.length_append, allV_len] at hsub
  have : R.length = t + 1 := by simp [R]
  omega

/-! ### distances to a sink -/
theorem dist_down {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (z : Config n) :
    ∀ D x, InV M L x → run M D x = some z → ∀ d, d ≤ D → ∃ y, InV M L y ∧ run M d y = some z := by
  intro D; induction D with
  | zero => intro x hx h d hd; exact ⟨x, hx, by rw [show d = 0 by omega]; exact h⟩
  | succ D ih =>
    intro x hx h d hd
    rcases Nat.lt_or_ge d (D + 1) with hl | hl
    · cases hs : step M x with
      | none => simp [run, hs] at h
      | some x' =>
        rw [run_succ' M _ _ _ hs] at h
        exact ih x' (step_closed M hp _ _ hx hs) h d (by omega)
    · exact ⟨x, hx, by rw [show d = D + 1 by omega]; exact h⟩

/-- **Sink-family count.** Every sink `z ∈ Zs` (≠ the halting configuration) with a configuration of
`V'` at distance `D z` contributes `D z + 1` unvisited configurations. -/
theorem sink_count {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (cfg : Nat → Config n) (t : Nat)
    (hr : IsRun M L cfg t) (Zs : List (Config n)) (D : Config n → Nat) (hZ : Zs.Nodup)
    (hz : ∀ z ∈ Zs, step M z = none ∧ z ≠ cfg t)
    (hD : ∀ z ∈ Zs, ∃ x, InV M L x ∧ run M (D z) x = some z)
    (U2 W : List (Config n)) (hU2 : U2.Nodup) (hin2 : ∀ x ∈ U2, InV M L x)
    (hW : ∀ x ∈ U2, ∀ i, i ≤ t → cfg i = x → x ∈ W)
    (hdisj : ∀ x ∈ U2, ∀ z ∈ Zs, ∀ d, d ≤ D z → run M d x ≠ some z) :
    t + 1 + (Zs.map (fun z => D z + 1)).sum + U2.length ≤ n * ((L + 1) * 2 ^ L) + W.length := by
  classical
  let ch : Config n → Nat → Config n := fun z d =>
    if h : ∃ x, InV M L x ∧ run M d x = some z then Classical.choose h else z
  have hch : ∀ z ∈ Zs, ∀ d, d ≤ D z → InV M L (ch z d) ∧ run M d (ch z d) = some z := by
    intro z hzm d hd
    obtain ⟨x, hx, hrx⟩ := hD z hzm
    have hex := dist_down M hp z (D z) x hx hrx d hd
    simp only [ch, dif_pos hex]
    exact Classical.choose_spec hex
  let U1 := Zs.flatMap (fun z => (List.range (D z + 1)).map (ch z))
  have hU1len : U1.length = (Zs.map (fun z => D z + 1)).sum := by
    simp only [U1, List.length_flatMap, List.length_map, List.length_range]
  have hmem : ∀ x ∈ U1, ∃ z ∈ Zs, ∃ d, d ≤ D z ∧ x = ch z d := by
    intro x hx
    simp only [U1, List.mem_flatMap, List.mem_map, List.mem_range] at hx
    obtain ⟨z, hz, d, hd, rfl⟩ := hx
    exact ⟨z, hz, d, by omega, rfl⟩
  have hU1 : U1.Nodup := by
    unfold List.Nodup
    rw [List.pairwise_flatMap]
    constructor
    · intro z hzm
      apply nodup_map_on _ _ List.nodup_range
      intro d hd d' hd' e
      simp only [List.mem_range] at hd hd'
      have h1 := hch z hzm d (by omega)
      have h2 := hch z hzm d' (by omega)
      rw [e] at h1
      exact (run_det M _ _ _ _ _ h1.2 (hz z hzm).1 h2.2 (hz z hzm).1).1
    · apply List.Pairwise.imp_of_mem _ hZ
      intro z z' hzm hzm' hne x hx y hy e
      simp only [List.mem_map, List.mem_range] at hx hy
      obtain ⟨d, hd, rfl⟩ := hx
      obtain ⟨d', hd', rfl⟩ := hy
      have h1 := hch z hzm d (by omega)
      have h2 := hch z' hzm' d' (by omega)
      rw [e] at h1
      exact hne (run_det M _ _ _ _ _ h1.2 (hz z hzm).1 h2.2 (hz z' hzm').1).2
  have hall : (U1 ++ U2).Nodup := by
    rw [List.nodup_append]
    refine ⟨hU1, hU2, ?_⟩
    intro a ha b hb e
    subst e
    obtain ⟨z, hzm, d, hd, rfl⟩ := hmem a ha
    exact hdisj _ hb z hzm d hd (hch z hzm d hd).2
  have := frame M cfg t hr (U1 ++ U2) W hall
    (by
      intro x hx; rw [List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨z, hzm, d, hd, rfl⟩ := hmem x hx; exact (hch z hzm d hd).1
      · exact hin2 x hx)
    (by
      intro x hx i hi e
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · obtain ⟨z, hzm, d, hd, rfl⟩ := hmem x hx
        exact absurd e (unvis_of_sink M cfg t hr _ z d (hch z hzm d hd).2 (hz z hzm).1 (hz z hzm).2 i hi)
      · exact hW x hx i hi e)
  rw [List.length_append, hU1len] at this
  omega

end ChampStab

/-! T4 — sink helpers and Case 1 (a second sink state). -/
namespace ChampStab
open DLBAParity DP017
variable {L : Nat} [PosL L]

theorem sink_marker {n : Nat} (M : Machine n) (hb : Balanced M) (z : Config n) (hz : InV M L z)
    (hs : step M z = none) : z.head = 0 ∨ z.head = L + 1 := by
  rcases hz.2 with h | h | h
  · obtain ⟨d, hd⟩ := interior_steps M hb z hz.1 h.1 h.2; rw [hs] at hd; cases hd
  · left; exact h.1
  · right; exact h.1

theorem sink_same {n : Nat} (M : Machine n) (z : Config n) (hz : InV M L z) (hs : step M z = none)
    (hm : z.head = 0 ∨ z.head = L + 1) (τ : List (Fin 2)) (hτ : τ.length = L) :
    step M ⟨z.state, z.head, τ⟩ = none :=
  marker_halt M z _ hs rfl rfl (by simp [hτ, hz.1]) (by rw [hz.1]; exact hm)

theorem run_one {n : Nat} (M : Machine n) (x z : Config n) (h : step M x = some z) : run M 1 x = some z := by
  rw [run_succ' M _ _ _ h]; rfl

theorem sink_pred {n : Nat} (M : Machine n) (hn : 1 ≤ L) (z : Config n) (hz : InV M L z)
    (hm : z.head = 0 ∨ z.head = L + 1) :
    ∃ x, InV M L x ∧ step M x = some z ∧ (z.head = 0 → x.head = 1) ∧ (z.head = L + 1 → x.head = L) := by
  rcases hm with h | h
  · have hl : isLst M z.state.val := by
      rcases hz.2 with h' | h' | h'
      · omega
      · exact h'.2
      · omega
    obtain ⟨x, hx, hs, hh⟩ := pred_exists_L M z hz hl (by omega)
    exact ⟨x, hx, hs, fun _ => by omega, fun _ => by omega⟩
  · have hr : isRst M z.state.val := by
      rcases hz.2 with h' | h' | h'
      · omega
      · omega
      · exact h'.2
    obtain ⟨x, hx, hs, hh⟩ := pred_exists_R M z hz hr (by omega) (by omega)
    exact ⟨x, hx, hs, fun _ => by omega, fun _ => by omega⟩

theorem len_filter_sum {α : Type} (p : α → Bool) : ∀ (l : List α),
    (l.filter p).length = (l.map (fun x => if p x then 1 else 0)).sum
  | [] => rfl
  | a :: l => by
    have := len_filter_sum p l
    cases h : p a <;> simp [List.filter, h] <;> omega

theorem len_filter_ne (n : Nat) (e : List (Fin 2)) (he : e.length = n) :
    ((allTapes n).filter (fun τ => decide (τ ≠ e))).length + 1 = 2 ^ n := by
  subst he
  rw [len_filter_sum, ← sum_gc e]
  congr 1
  apply sum_map_congr; intro x _; simp only [gc]; by_cases h : x = e <;> simp [h]

def sinkList {n : Nat} (L : Nat) (X : Fin n) (h : Nat) (e : List (Fin 2)) : List (Config n) :=
  ((allTapes L).filter (fun τ => decide (τ ≠ e))).map (fun τ => ⟨X, h, τ⟩)

def blockList {n : Nat} (L : Nat) (X : Fin n) (h : Nat) : List (Config n) :=
  (allTapes L).map (fun τ => ⟨X, h, τ⟩)

theorem sinkList_nodup {n : Nat} (X : Fin n) (h : Nat) (e : List (Fin 2)) : (sinkList L X h e).Nodup :=
  nodup_map_on _ _ (List.Sublist.nodup List.filter_sublist (allTapes_nodup L))
    (by intro x _ y _ hxy; simpa using hxy)

theorem blockList_nodup {n : Nat} (X : Fin n) (h : Nat) : (blockList L X h).Nodup :=
  nodup_map_on _ _ (allTapes_nodup L) (by intro x _ y _ hxy; simpa using hxy)

theorem mem_sinkList {n : Nat} (X : Fin n) (h : Nat) (e : List (Fin 2)) (c : Config n) :
    c ∈ sinkList L X h e ↔ ∃ τ, τ.length = L ∧ τ ≠ e ∧ c = ⟨X, h, τ⟩ := by
  simp only [sinkList, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨τ, ⟨hτ, hne⟩, rfl⟩
    exact ⟨τ, len_of_mem_allTapes L τ hτ, hne, rfl⟩
  · rintro ⟨τ, hl, hne, rfl⟩; exact ⟨τ, ⟨mem_allTapes' L τ hl, hne⟩, rfl⟩

theorem mem_blockList {n : Nat} (X : Fin n) (h : Nat) (c : Config n) :
    c ∈ blockList L X h ↔ ∃ τ, τ.length = L ∧ c = ⟨X, h, τ⟩ := by
  simp only [blockList, List.mem_map]
  constructor
  · rintro ⟨τ, hτ, rfl⟩; exact ⟨τ, len_of_mem_allTapes L τ hτ, rfl⟩
  · rintro ⟨τ, hl, rfl⟩; exact ⟨τ, mem_allTapes' L τ hl, rfl⟩

theorem blockList_len {n : Nat} (X : Fin n) (h : Nat) : (blockList L X h).length = 2 ^ L := by
  simp [blockList, allTapes_len]

theorem sinkList_len {n : Nat} (X : Fin n) (h : Nat) (e : List (Fin 2)) (he : e.length = L) :
    (sinkList L X h e).length + 1 = 2 ^ L := by
  simp only [sinkList, List.length_map]; exact len_filter_ne L e he

/-- Facts about the halting sinks `(X, 0, τ)`, `τ ≠ e`. -/
theorem left_sinks {n : Nat} (M : Machine n) (hb : Balanced M) (cfg : Nat → Config n) (t : Nat)
    (hr : IsRun M L cfg t) (h0 : (cfg t).head = 0) :
    ∀ z ∈ sinkList L (cfg t).state 0 (cfg t).tape, step M z = none ∧ z ≠ cfg t ∧ InV M L z := by
  intro z hz
  rw [mem_sinkList] at hz
  obtain ⟨τ, hl, hne, rfl⟩ := hz
  have hv := hr.inV t (Nat.le_refl _)
  refine ⟨?_, fun e => hne (by rw [← e]), ⟨hl, ?_⟩⟩
  · have := sink_same M (cfg t) hv hr.halt (Or.inl h0) τ hl
    rw [h0] at this; exact this
  · have := hv.2; rw [h0] at this; exact this

/-- **Case 1**: a sink in `V'` other than the `(X, 0, ·)`. -/
theorem case1 {n : Nat} (M : Machine n) (hn : 3 ≤ L) (hb : Balanced M) (hp : ∀ s, s < n → Pure M s)
    (cfg : Nat → Config n) (t : Nat) (hr : IsRun M L cfg t) (h0 : (cfg t).head = 0)
    (z : Config n) (hz : InV M L z) (hzs : step M z = none)
    (hne : ¬ (z.state = (cfg t).state ∧ z.head = 0)) :
    t + 4 * 2 ^ L ≤ n * ((L + 1) * 2 ^ L) + 1 := by
  have hm := sink_marker M hb z hz hzs
  let A := sinkList L (cfg t).state 0 (cfg t).tape
  let B := blockList L z.state z.head
  have hA := left_sinks M hb cfg t hr h0
  have hB : ∀ y ∈ B, step M y = none ∧ y ≠ cfg t ∧ InV M L y := by
    intro y hy
    rw [mem_blockList] at hy
    obtain ⟨τ, hl, rfl⟩ := hy
    refine ⟨sink_same M z hz hzs hm τ hl, fun e => hne ?_, ⟨hl, hz.2⟩⟩
    have e1 := congrArg Config.state e; have e2 := congrArg Config.head e
    simp at e1 e2; exact ⟨e1, by omega⟩
  have hZ : (A ++ B).Nodup := by
    rw [List.nodup_append]
    refine ⟨sinkList_nodup _ _ _, blockList_nodup _ _, ?_⟩
    intro a ha b hb' e
    subst e
    rw [mem_sinkList] at ha; rw [mem_blockList] at hb'
    obtain ⟨τ, _, _, rfl⟩ := ha
    obtain ⟨τ', _, e⟩ := hb'
    simp at e
    exact hne ⟨e.1.symm, e.2.1.symm⟩
  have hall : ∀ y ∈ A ++ B, step M y = none ∧ y ≠ cfg t ∧ InV M L y := by
    intro y hy; rw [List.mem_append] at hy
    rcases hy with hy | hy
    · exact hA y hy
    · exact hB y hy
  have := sink_count M hp cfg t hr (A ++ B) (fun _ => 1) hZ
    (fun y hy => ⟨(hall y hy).1, (hall y hy).2.1⟩)
    (by
      intro y hy
      have hy' := hall y hy
      obtain ⟨x, hx, hs, _⟩ := sink_pred M (by omega) y hy'.2.2 (sink_marker M hb y hy'.2.2 hy'.1)
      exact ⟨x, hx, run_one M x y hs⟩)
    [] [] (by simp) (by simp) (by simp) (by simp)
  rw [sum_map_const, List.length_append] at this
  have h1 : A.length + 1 = 2 ^ L := sinkList_len (cfg t).state 0 (cfg t).tape (hr.inV t (Nat.le_refl _)).1
  have h2 : B.length = 2 ^ L := blockList_len z.state z.head
  simp only [List.length_nil] at this
  have : 2 ≤ 2 ^ L := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ L))
  omega

end ChampStab

/-! T4 — Case 2a: an L-state `S'` fed by no right-marker entry. -/
namespace ChampStab
open DLBAParity DP017
variable {L : Nat} [PosL L]

theorem step_rend {n : Nat} (M : Machine n) (c d : Config n) (hl : c.tape.length = L) (hh : c.head = L + 1)
    (hs : step M c = some d) : M.δ c.state .rend = some (d.state, .rend, .L) ∧ d.head = L ∧ d.tape = c.tape := by
  have rc : DLBAParity.read c = .rend := by simp [DLBAParity.read, hh, hl]
  unfold step at hs
  rw [rc] at hs
  rcases hδ : M.δ c.state .rend with _ | ⟨q', s, dir⟩
  · rw [hδ] at hs; simp at hs
  · rw [hδ] at hs
    cases s <;> cases dir <;> simp [hh, hl] at hs
    all_goals (first | omega | (subst hs; simp))

theorem run_one_inv {n : Nat} (M : Machine n) (x z : Config n) (h : run M 1 x = some z) : step M x = some z := by
  simp only [run] at h
  cases hs : step M x with
  | none => rw [hs] at h; simp at h
  | some y => rw [hs] at h; simp [run] at h; rw [h]

/-- No configuration of `V'` steps into `(S', n, τ)`. -/
theorem no_pred_2a {n : Nat} (M : Machine n) (hn : 2 ≤ L) (hp : ∀ s, s < n → Pure M s) (S' : Fin n) (hS : isLst M S'.val)
    (hnf : ∀ p : Fin n, isRst M p.val → M.δ p .rend ≠ some (S', .rend, .L))
    (x c : Config n) (hxs : x.state = S') (hxh : x.head = L) (hc : InV M L c) (hs : step M c = some x) : False := by
  rcases step_moves M c x hs with h | h
  · obtain ⟨b, hbv⟩ := exists_get c.tape (c.head - 1) (by rw [hc.1]; omega)
    have hn1 : 1 ≤ c.head := by
      rcases hc.2 with h' | h' | h'
      · exact h'.1
      · have := c.state.isLt; omega
      · omega
    have := into_Rst M hp c x b (by omega) hbv hs h
    rw [hxs] at this
    exact rst_not_lst M _ ⟨this, hS⟩
  · have hh : c.head = L + 1 := by omega
    have hr : isRst M c.state.val := by
      rcases hc.2 with h' | h' | h'
      · omega
      · omega
      · exact h'.2
    obtain ⟨hδ, _, _⟩ := step_rend M c x hc.1 hh hs
    rw [hxs] at hδ
    exact hnf c.state hr hδ

theorem case2a {n : Nat} (M : Machine n) (hn : 3 ≤ L) (hb : Balanced M) (hp : ∀ s, s < n → Pure M s)
    (cfg : Nat → Config n) (t : Nat) (hr : IsRun M L cfg t) (h0 : (cfg t).head = 0)
    (S' : Fin n) (hS : isLst M S'.val)
    (hnf : ∀ p : Fin n, isRst M p.val → M.δ p .rend ≠ some (S', .rend, .L)) :
    t + 4 * 2 ^ L ≤ n * ((L + 1) * 2 ^ L) + 3 := by
  let A := sinkList L (cfg t).state 0 (cfg t).tape
  have hA := left_sinks M hb cfg t hr h0
  let nxt : Config n → Config n := fun x => (step M x).getD x
  let S1 := blockList L S' L
  let S2 := S1.map nxt
  have hS1 : ∀ x ∈ S1, x.state = S' ∧ x.head = L ∧ InV M L x ∧ step M x = some (nxt x) := by
    intro x hx
    rw [mem_blockList] at hx
    obtain ⟨τ, hl, rfl⟩ := hx
    have hv : InV M L ⟨S', L, τ⟩ := ⟨hl, Or.inl ⟨show 1 ≤ L by omega, Nat.le_refl L⟩⟩
    obtain ⟨d, hd⟩ := interior_steps M hb ⟨S', L, τ⟩ hl (show 1 ≤ L by omega) (Nat.le_refl L)
    exact ⟨rfl, rfl, hv, by simp [nxt, hd]⟩
  have hS2 : ∀ y ∈ S2, ∃ x ∈ S1, step M x = some y ∧ InV M L y ∧ (y.head + 1 = L ∨ y.head = L + 1) := by
    intro y hy
    simp only [S2, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨_, hxh, hxv, hxs⟩ := hS1 x hx
    refine ⟨x, hx, hxs, step_closed M hp _ _ hxv hxs, ?_⟩
    rcases step_moves M _ _ hxs with h | h <;> omega
  -- visits of S1: only at time 0
  have hv1 : ∀ x ∈ S1, ∀ i, i ≤ t → cfg i = x → i = 0 := by
    intro x hx i hi e
    obtain ⟨hxs, hxh, _, _⟩ := hS1 x hx
    rcases Nat.eq_zero_or_pos i with h | h
    · exact h
    · exfalso
      have := hr.step_ok (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega, e] at this
      exact no_pred_2a M (by omega) hp S' hS hnf x _ hxs hxh (hr.inV (i - 1) (by omega)) this
  let U2 := S1 ++ S2
  let W := [cfg 0, cfg 1]
  have hU2n : U2.Nodup := by
    rw [List.nodup_append]
    refine ⟨blockList_nodup _ _, ?_, ?_⟩
    · apply nodup_map_on _ _ (blockList_nodup _ _)
      intro x hx x' hx' e
      obtain ⟨_, hxh, hxv, hxs⟩ := hS1 x hx
      obtain ⟨_, hxh', hxv', hxs'⟩ := hS1 x' hx'
      rw [← e] at hxs'
      exact pred_unique M hb hp x x' _ hxv hxv' hxs hxs' ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · intro a ha b hb' e
      subst e
      obtain ⟨_, hah, _, _⟩ := hS1 a ha
      obtain ⟨_, _, _, _, h⟩ := hS2 a hb'
      omega
  have hin2 : ∀ x ∈ U2, InV M L x := by
    intro x hx; rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact (hS1 x hx).2.2.1
    · obtain ⟨_, _, _, h, _⟩ := hS2 x hx; exact h
  have hW : ∀ x ∈ U2, ∀ i, i ≤ t → cfg i = x → x ∈ W := by
    intro x hx i hi e
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · have := hv1 x hx i hi e; subst this; simp [W, e]
    · obtain ⟨x1, hx1, hs1, hyv, hyh⟩ := hS2 x hx
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; simp [W, e]
      · have hst := hr.step_ok (i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega, e] at hst
        have hcv := hr.inV (i - 1) (by omega)
        obtain ⟨_, hx1h, hx1v, _⟩ := hS1 x1 hx1
        -- the predecessor cfg (i-1) is interior
        have hint : 1 ≤ (cfg (i - 1)).head ∧ (cfg (i - 1)).head ≤ L := by
          rcases step_moves M _ _ hst with hm | hm
          · rcases hcv.2 with h' | h' | h'
            · exact h'
            · omega
            · omega
          · rcases hcv.2 with h' | h' | h'
            · exact h'
            · omega
            · omega
        have := pred_unique M hb hp _ _ _ hcv hx1v hst hs1 hint ⟨by omega, by omega⟩
        have h1 := hv1 x1 hx1 (i - 1) (by omega) this
        have : i = 1 := by omega
        subst this; simp [W, e]
  have hdisj : ∀ x ∈ U2, ∀ z ∈ A, ∀ d, d ≤ 1 → run M d x ≠ some z := by
    intro x hx z hz d hd hrun
    have hxh : x.head + 1 = L ∨ x.head = L ∨ x.head = L + 1 := by
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · right; left; exact (hS1 x hx).2.1
      · obtain ⟨_, _, _, _, h⟩ := hS2 x hx; omega
    rw [mem_sinkList] at hz
    obtain ⟨τ, _, _, rfl⟩ := hz
    rcases (by omega : d = 0 ∨ d = 1) with h | h
    · subst h; simp [run] at hrun; subst hrun; simp at hxh; omega
    · subst h
      have := step_moves M _ _ (run_one_inv M _ _ hrun)
      simp at this; omega
  have := sink_count M hp cfg t hr A (fun _ => 1) (sinkList_nodup _ _ _)
    (fun y hy => ⟨(hA y hy).1, (hA y hy).2.1⟩)
    (by
      intro y hy
      have hy' := hA y hy
      obtain ⟨x, hx, hs, _⟩ := sink_pred M (by omega) y hy'.2.2 (sink_marker M hb y hy'.2.2 hy'.1)
      exact ⟨x, hx, run_one M x y hs⟩)
    U2 W hU2n hin2 hW hdisj
  rw [sum_map_const] at this
  have h1 : A.length + 1 = 2 ^ L := sinkList_len (cfg t).state 0 (cfg t).tape (hr.inV t (Nat.le_refl _)).1
  have h2 : U2.length = 2 ^ L + 2 ^ L := by
    simp [U2, S2, S1, blockList_len]
  have h3 : W.length = 2 := rfl
  omega

end ChampStab
