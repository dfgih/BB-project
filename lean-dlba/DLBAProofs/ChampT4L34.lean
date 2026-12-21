import DLBAProofs.ChampT4L2

/-! T4 — Lemma 2 tools: splicing a tape suffix, marker steps, walks. -/
namespace ChampStab
open DLBAParity DP017
variable {L : Nat} [PosL L]

def splice (l τ : List (Fin 2)) (k : Nat) : List (Fin 2) := l.take k ++ τ.drop k

theorem splice_len (l τ : List (Fin 2)) (k : Nat) (h : τ.length = l.length) (hk : k ≤ l.length) :
    (splice l τ k).length = l.length := by
  simp [splice, List.length_take, List.length_drop]; omega

theorem splice_get_lt (l τ : List (Fin 2)) (k i : Nat) (hi : i < k) (hk : k ≤ l.length) :
    (splice l τ k)[i]? = l[i]? := by
  unfold splice
  rw [List.getElem?_append_left (by simp; omega)]
  simp [List.getElem?_take, hi]

theorem splice_set (l τ : List (Fin 2)) (k i : Nat) (w : Fin 2) (hi : i < k) (hk : k ≤ l.length) :
    (splice l τ k).set i w = splice (l.set i w) τ k := by
  unfold splice
  rw [List.set_append_left _ _ (by simp; omega)]
  congr 1
  apply List.ext_getElem?; intro j
  simp only [List.getElem?_set, List.getElem?_take, List.length_take]
  have hm : min k l.length = k := by omega
  rw [hm]
  by_cases hij : i = j <;> by_cases hjk : j < k <;> simp [hij, hjk]
  all_goals (try omega)
  all_goals (subst hij; simp [hjk, show i < l.length by omega])

theorem step_lend {n : Nat} (M : Machine n) (c d : Config n) (hh : c.head = 0)
    (hs : step M c = some d) : M.δ c.state .lend = some (d.state, .lend, .R) ∧ d.head = 1 ∧ d.tape = c.tape := by
  have rc : DLBAParity.read c = .lend := by simp [DLBAParity.read, hh]
  unfold step at hs
  rw [rc] at hs
  rcases hδ : M.δ c.state .lend with _ | ⟨q', s, dir⟩
  · rw [hδ] at hs; simp at hs
  · rw [hδ] at hs
    cases s <;> cases dir <;> simp [hh] at hs
    all_goals (first | omega | (obtain ⟨_, hs⟩ := hs; subst hs; simp) | (subst hs; simp))

theorem step_of_lend {n : Nat} (M : Machine n) (c : Config n) (q' : Fin n) (hh : c.head = 0)
    (hδ : M.δ c.state .lend = some (q', .lend, .R)) : step M c = some ⟨q', 1, c.tape⟩ := by
  have rc : DLBAParity.read c = .lend := by simp [DLBAParity.read, hh]
  unfold step; rw [rc, hδ]; simp [hh]

theorem step_of_rend {n : Nat} (M : Machine n) (c : Config n) (q' : Fin n) (hh : c.head = c.tape.length + 1)
    (hδ : M.δ c.state .rend = some (q', .rend, .L)) : step M c = some ⟨q', c.tape.length, c.tape⟩ := by
  have rc : DLBAParity.read c = .rend := by simp [DLBAParity.read, hh]
  unfold step; rw [rc, hδ]; simp [hh]

/-- Steps with the head left of cell `k + 1` ignore the tape from cell `k + 1` on. -/
theorem step_splice {n : Nat} (M : Machine n) (c d : Config n) (τ : List (Fin 2)) (k : Nat)
    (hk : c.head ≤ k) (hkl : k ≤ c.tape.length) (hs : step M c = some d) :
    step M ⟨c.state, c.head, splice c.tape τ k⟩ = some ⟨d.state, d.head, splice d.tape τ k⟩ := by
  by_cases h0 : c.head = 0
  · obtain ⟨hδ, hd1, hdt⟩ := step_lend M c d h0 hs
    rw [step_of_lend M ⟨c.state, c.head, splice c.tape τ k⟩ d.state h0 hδ, hd1, hdt]
  · obtain ⟨b, hbv⟩ := exists_get c.tape (c.head - 1) (by omega)
    have hbv' : (splice c.tape τ k)[c.head - 1]? = some b := by
      rw [splice_get_lt _ _ _ _ (by omega) hkl]; exact hbv
    rcases step_moves M c d hs with hR | hL
    · obtain ⟨w, hδ⟩ := step_R_full M c d b h0 hbv hs hR
      have e1 := step_of_R M c b d.state w h0 (by omega) hbv hδ
      rw [hs] at e1; replace e1 := Option.some.inj e1
      have hlen : c.head ≤ (splice c.tape τ k).length := by
        simp [splice, List.length_take]; omega
      rw [step_of_R M ⟨c.state, c.head, splice c.tape τ k⟩ b d.state w h0 hlen hbv' hδ]
      rw [e1]; simp only
      rw [splice_set _ _ _ _ _ (by omega) hkl]
    · obtain ⟨w, hδ⟩ := step_L_full M c d b h0 hbv hs hL.symm
      have e1 := step_of_L M c b d.state w h0 hbv hδ
      rw [hs] at e1; replace e1 := Option.some.inj e1
      rw [step_of_L M ⟨c.state, c.head, splice c.tape τ k⟩ b d.state w h0 hbv' hδ]
      rw [e1]; simp only
      rw [splice_set _ _ _ _ _ (by omega) hkl]

/-- The last time a property holds before it fails at `t`. -/
theorem exists_last (P : Nat → Prop) : ∀ t i0, i0 ≤ t → P i0 → ¬ P t →
    ∃ j, j < t ∧ P j ∧ ∀ i, j < i → i ≤ t → ¬ P i := by
  intro t; induction t with
  | zero => intro i0 h hp hn; rw [show i0 = 0 by omega] at hp; exact absurd hp hn
  | succ t ih =>
    intro i0 h hp hn
    by_cases ht : P t
    · exact ⟨t, by omega, ht, fun i h1 h2 => by rw [show i = t + 1 by omega]; exact hn⟩
    · have hi0 : i0 ≤ t := by
        rcases Nat.lt_or_ge i0 (t + 1) with h' | h'
        · omega
        · rw [show i0 = t + 1 by omega] at hp; exact absurd hp hn
      obtain ⟨j, hj, hpj, hall⟩ := ih i0 hi0 hp ht
      refine ⟨j, by omega, hpj, fun i h1 h2 => ?_⟩
      rcases Nat.lt_or_ge i (t + 1) with h' | h'
      · exact hall i h1 (by omega)
      · rw [show i = t + 1 by omega]; exact hn

theorem head_walk {n : Nat} (M : Machine n) (cfg : Nat → Config n) (t : Nat) (hr : IsRun M L cfg t) :
    ∀ k i, i + k = t → (cfg i).head ≤ (cfg t).head + k := by
  intro k; induction k with
  | zero => intro i h; rw [show i = t by omega]; omega
  | succ k ih =>
    intro i h
    have := ih (i + 1) (by omega)
    have := step_moves M _ _ (hr.step_ok i (by omega))
    omega

end ChampStab

/-! T4 — Lemma 2 (mimic) and Case 2b: every L-state is fed by a right-marker entry. -/
namespace ChampStab
open DLBAParity DP017
variable {L : Nat} [PosL L]

def Fed {n : Nat} (M : Machine n) : Prop :=
  ∀ s : Fin n, isLst M s.val → ∃ p : Fin n, isRst M p.val ∧ M.δ p .rend = some (s, .rend, .L)

theorem has_pred {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (hfed : Fed M)
    (y : Config n) (hy : InV M L y) (h2 : 2 ≤ y.head) :
    ∃ c, InV M L c ∧ step M c = some y ∧ y.head ≤ c.head + 1 := by
  have hn : y.head ≤ L + 1 := by rcases hy.2 with h | h | h <;> omega
  rcases pure_cases M hp y.state with hr | hl
  · obtain ⟨c, hc, hs, hh⟩ := pred_exists_R M y hy hr h2 hn
    exact ⟨c, hc, hs, by omega⟩
  · by_cases hlt : y.head + 1 ≤ L
    · obtain ⟨c, hc, hs, hh⟩ := pred_exists_L M y hy hl hlt
      exact ⟨c, hc, hs, by omega⟩
    · have hyn : y.head = L := by
        rcases hy.2 with h | h | h
        · omega
        · omega
        · exact absurd ⟨h.2, hl⟩ (rst_not_lst M _)
      obtain ⟨p, hpr, hδ⟩ := hfed y.state hl
      refine ⟨⟨p, L + 1, y.tape⟩, ⟨hy.1, Or.inr (Or.inr ⟨rfl, hpr⟩)⟩, ?_, by simp; omega⟩
      rw [step_of_rend M ⟨p, L + 1, y.tape⟩ y.state (by simp [hy.1]) hδ]
      simp only [hy.1]; congr 1
      show _ = (⟨y.state, y.head, y.tape⟩ : Config n); rw [hyn]

theorem back_chain {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) (hfed : Fed M) :
    ∀ m (y z : Config n) (d : Nat), InV M L y → m + 1 ≤ y.head → run M d y = some z →
      ∃ x, InV M L x ∧ run M (d + m) x = some z := by
  intro m; induction m with
  | zero => intro y z d hy _ h; exact ⟨y, hy, h⟩
  | succ m ih =>
    intro y z d hy hh h
    obtain ⟨c, hc, hs, hch⟩ := has_pred M hp hfed y hy (by omega)
    obtain ⟨x, hx, hrx⟩ := ih c z (d + 1) hc (by omega) (by rw [run_succ' M _ _ _ hs]; exact h)
    exact ⟨x, hx, by rw [show d + (m + 1) = d + 1 + m by omega]; exact hrx⟩

theorem fd_spec : ∀ (τ e : List (Fin 2)), τ.length = e.length → τ ≠ e →
    fd τ e < τ.length ∧ splice e τ (fd τ e) = τ
  | [], [], _, h => (h rfl).elim
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: τ, b :: e, hl, hne => by
    by_cases hab : a = b
    · subst hab
      have hne' : τ ≠ e := fun h => hne (by rw [h])
      obtain ⟨h1, h2⟩ := fd_spec τ e (by simpa using hl) hne'
      simp only [fd, if_true, List.length_cons]
      refine ⟨by omega, ?_⟩
      unfold splice at h2 ⊢
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      rw [h2]
    · simp only [fd, if_neg hab, List.length_cons, splice, List.take_zero, List.drop_zero, List.nil_append]
      exact ⟨by omega, trivial⟩

/-- **Lemma 2 (mimic)**, distance form: for `τ ≠ e` the sink `(X, 0, τ)` has a configuration of `V'` at
distance `2 fd(τ, e) + 1`. -/
theorem mimic {n : Nat} (M : Machine n) (hb : Balanced M) (hp : ∀ s, s < n → Pure M s) (hfed : Fed M)
    (cfg : Nat → Config n) (t : Nat) (hr : IsRun M L cfg t) (h0 : (cfg t).head = 0)
    (i0 : Nat) (hi0 : i0 ≤ t) (hvn : (cfg i0).head = L)
    (τ : List (Fin 2)) (hτl : τ.length = L) (hne : τ ≠ (cfg t).tape) :
    ∃ x, InV M L x ∧ run M (2 * fd τ (cfg t).tape + 1) x = some ⟨(cfg t).state, 0, τ⟩ := by
  have hlen : ∀ i, i ≤ t → (cfg i).tape.length = L := fun i hi => (hr.inV i hi).1
  have he := hlen t (Nat.le_refl _)
  obtain ⟨hk, hsp⟩ := fd_spec τ (cfg t).tape (by rw [hτl, he]) hne
  generalize hkd : fd τ (cfg t).tape = k at hk hsp
  rw [hτl] at hk
  obtain ⟨j, hjt, hj, hall⟩ := exists_last (fun i => k + 1 ≤ (cfg i).head) t i0 hi0 (show k + 1 ≤ (cfg i0).head by omega)
    (show ¬ (k + 1 ≤ (cfg t).head) by omega)
  simp only [Nat.not_le] at hall hj
  have hj1 := hall (j + 1) (by omega) (by omega)
  have hstj := hr.step_ok j hjt
  have hmv := step_moves M _ _ hstj
  have hjk : (cfg j).head = k + 1 := by omega
  have hj1k : (cfg (j + 1)).head = k := by omega
  let y : Nat → Config n := fun i => ⟨(cfg i).state, (cfg i).head, splice (cfg i).tape τ k⟩
  have runy : ∀ m i, j + 1 ≤ i → i + m = t → run M m (y i) = some (y t) := by
    intro m; induction m with
    | zero => intro i _ h; rw [show i = t by omega]; rfl
    | succ m ih =>
      intro i hi h
      have hs := step_splice M (cfg i) (cfg (i + 1)) τ k
        (by have := hall i (by omega) (by omega); omega) (by rw [hlen i (by omega)]; omega)
        (hr.step_ok i (by omega))
      rw [run_succ' M _ _ _ hs]
      exact ih (i + 1) (by omega) (by omega)
  have hyt : y t = ⟨(cfg t).state, 0, τ⟩ := by
    simp only [y, h0]; rw [hsp]
  have hyv : InV M L (y (j + 1)) := by
    have hv := hr.inV (j + 1) (by omega)
    refine ⟨?_, hv.2⟩
    simp only [y]; rw [splice_len _ _ _ (by rw [hτl, hlen (j+1) (by omega)]) (by rw [hlen (j+1) (by omega)]; omega)]
    exact hv.1
  have hyl : isLst M (y (j + 1)).state.val := by
    obtain ⟨b, hbv⟩ := exists_get (cfg j).tape ((cfg j).head - 1) (by rw [hlen j (by omega)]; omega)
    exact into_Lst M hp _ (cfg (j + 1)) b (by omega) hbv hstj (by omega)
  obtain ⟨y2, hy2v, hy2s, hy2h⟩ := pred_exists_L M (y (j + 1)) hyv hyl (by simp only [y]; omega)
  have hr2 : run M (t - (j + 1) + 1) y2 = some (y t) := by
    rw [run_succ' M _ _ _ hy2s]; exact runy _ _ (Nat.le_refl _) (by omega)
  obtain ⟨x, hx, hrx⟩ := back_chain M hp hfed k y2 (y t) _ hy2v (by simp only [y] at hy2h; omega) hr2
  have hwalk := head_walk M cfg t hr (t - (j + 1)) (j + 1) (by omega)
  rw [h0, hj1k] at hwalk
  rw [hyt] at hrx
  exact dist_down M hp _ _ x hx hrx _ (by omega)

end ChampStab

/-! T4 — Case 2b assembled. -/
namespace ChampStab
open DLBAParity DP017
variable {L : Nat} [PosL L]

theorem sum_filter_map {α : Type} (p : α → Bool) (f : α → Nat) : ∀ (l : List α),
    ((l.filter p).map f).sum = (l.map (fun x => if p x then f x else 0)).sum
  | [] => rfl
  | a :: l => by
    have := sum_filter_map p f l
    cases h : p a <;> simp [List.filter, h, this]

omit [PosL L] in
theorem n_pow_bound (n : Nat) (hn : 4 ≤ n) : 4 * 2 ^ L ≤ n * 2 ^ L + 2 * L + 4 := by
  have := Nat.mul_le_mul_right (2 ^ L) hn; omega

/-- **Case 2b**: every L-state is fed by a right-marker entry. -/
theorem case2b {n : Nat} (M : Machine n) (hn : 3 ≤ L) (hn4 : 4 ≤ n) (hb : Balanced M) (hp : ∀ s, s < n → Pure M s)
    (hfed : Fed M) (cfg : Nat → Config n) (t : Nat) (hr : IsRun M L cfg t) (h0 : (cfg t).head = 0) :
    t + 1 + 4 * 2 ^ L ≤ n * ((L + 1) * 2 ^ L) + 2 * L + 4 := by
  have he : (cfg t).tape.length = L := (hr.inV t (Nat.le_refl _)).1
  by_cases hvis : ∃ i, i ≤ t ∧ (cfg i).head = L
  · obtain ⟨i0, hi0, hvn⟩ := hvis
    let e := (cfg t).tape
    let A := sinkList L (cfg t).state 0 e
    have hA := left_sinks M hb cfg t hr h0
    let D : Config n → Nat := fun z => 2 * fd z.tape e + 1
    have := sink_count M hp cfg t hr A D (sinkList_nodup _ _ _)
      (fun y hy => ⟨(hA y hy).1, (hA y hy).2.1⟩)
      (by
        intro y hy
        have hy' := hy
        rw [mem_sinkList] at hy'
        obtain ⟨τ, hl, hne, rfl⟩ := hy'
        exact mimic M hb hp hfed cfg t hr h0 i0 hi0 hvn τ hl hne)
      [] [] (by simp) (by simp) (by simp) (by simp)
    have hsum : (A.map (fun z => D z + 1)).sum = ((allTapes L).map (gv e)).sum := by
      simp only [A, sinkList, List.map_map]
      rw [sum_filter_map]
      apply sum_map_congr; intro x _
      simp only [Function.comp, D, gv, decide_eq_true_eq]
      by_cases h : x = e <;> simp [h]
    have hv2 : ((allTapes L).map (gv e)).sum + 2 * L + 4 = 4 * 2 ^ L := by
      have := sum_v2 e; rwa [show e.length = L from he] at this
    simp only [List.length_nil] at this
    rw [hsum] at this
    omega
  · -- the run never visits cell n: all n·2^n configurations on cell n are unvisited
    let U := (List.finRange n).flatMap (fun s => blockList L s L)
    have hU : U.Nodup := by
      unfold List.Nodup
      rw [List.pairwise_flatMap]
      refine ⟨fun s _ => blockList_nodup s L, ?_⟩
      apply List.Pairwise.imp_of_mem _ (List.nodup_finRange n)
      intro s s' _ _ hne x hx y hy e
      rw [mem_blockList] at hx hy
      obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy
      simp at e; exact hne e.1
    have hmem : ∀ x ∈ U, x.head = L ∧ InV M L x := by
      intro x hx
      simp only [U, List.mem_flatMap] at hx
      obtain ⟨s, _, hx⟩ := hx
      rw [mem_blockList] at hx
      obtain ⟨τ, hl, rfl⟩ := hx
      exact ⟨rfl, hl, Or.inl ⟨show 1 ≤ L by omega, Nat.le_refl L⟩⟩
    have := frame M cfg t hr U [] hU (fun x hx => (hmem x hx).2)
      (by intro x hx i hi e; exact absurd ⟨i, hi, by rw [e]; exact (hmem x hx).1⟩ hvis)
    have hlen : U.length = n * 2 ^ L := by
      simp only [U, List.length_flatMap, blockList_len]
      rw [sum_map_const, List.length_finRange]
    have := n_pow_bound (L := L) n hn4
    simp only [List.length_nil] at *
    omega

end ChampStab

/-! T4 — L9: left-halting runs (any start). -/
namespace ChampStab
open DLBAParity DP017
variable {L : Nat} [PosL L]

theorem t4_left {n : Nat} (M : Machine n) (hn : 3 ≤ L) (hn4 : 4 ≤ n) (hb : Balanced M) (hp : ∀ s, s < n → Pure M s)
    (cfg : Nat → Config n) (t : Nat) (hr : IsRun M L cfg t) (h0 : (cfg t).head = 0) :
    t + 1 + 4 * 2 ^ L ≤ n * ((L + 1) * 2 ^ L) + 2 * L + 4 := by
  by_cases hfed : Fed M
  · exact case2b M hn hn4 hb hp hfed cfg t hr h0
  · unfold Fed at hfed
    simp only [Classical.not_forall, not_exists, not_and] at hfed
    obtain ⟨S', hS, hnf⟩ := hfed
    have := case2a M hn hb hp cfg t hr h0 S' hS (fun p hpr h => hnf p hpr h)
    omega

end ChampStab

/-! T4 — L10: the mirror machine (right-halting runs). -/
namespace ChampStab
open DLBAParity DP017
variable {L : Nat} [PosL L]

def mirCell : Cell → Cell
  | .lend => .rend
  | .rend => .lend
  | .work a => .work a

def mirDir : Dir → Dir
  | .L => .R
  | .R => .L

def mirM {n : Nat} (M : Machine n) : Machine n :=
  ⟨fun s c => (M.δ s (mirCell c)).map (fun x => (x.1, mirCell x.2.1, mirDir x.2.2))⟩

def mirC {n : Nat} (L : Nat) (c : Config n) : Config n := ⟨c.state, L + 1 - c.head, c.tape.reverse⟩

theorem reverse_set (l : List (Fin 2)) (i : Nat) (w : Fin 2) (hi : i < l.length) :
    (l.set i w).reverse = l.reverse.set (l.length - 1 - i) w := by
  apply List.ext_getElem?; intro j
  rcases Nat.lt_or_ge j l.length with hj | hj
  · rw [List.getElem?_reverse (by simp; omega), List.getElem?_set, List.getElem?_set,
      List.getElem?_reverse hj]
    simp only [List.length_set, List.length_reverse]
    by_cases h : i = l.length - 1 - j
    · rw [if_pos h]; simp [show l.length - 1 - i = j by omega, hi, hj]
    · rw [if_neg h, if_neg (by omega)]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem read_mir {n : Nat} (c : Config n) (hl : c.tape.length = L) (hh : c.head ≤ L + 1) :
    DLBAParity.read (mirC L c) = mirCell (DLBAParity.read c) := by
  unfold DLBAParity.read mirC
  by_cases h0 : c.head = 0
  · simp [h0, mirCell]
    rw [List.getElem?_eq_none (by simp; omega)]
  · by_cases hn : c.head = L + 1
    · simp [hn, mirCell, hl]
    · have h1 : L + 1 - c.head ≠ 0 := by omega
      simp only [h1, h0, if_false]
      rw [List.getElem?_reverse (by omega)]
      simp only [hl]
      rw [show L - 1 - (L + 1 - c.head - 1) = c.head - 1 by omega]
      obtain ⟨b, hb⟩ := exists_get c.tape (c.head - 1) (by omega)
      rw [hb]; rfl

theorem mirCell_mirCell (x : Cell) : mirCell (mirCell x) = x := by cases x <;> rfl

theorem step_mir {n : Nat} (M : Machine n) (c : Config n) (hl : c.tape.length = L) (hh : c.head ≤ L + 1) :
    step (mirM M) (mirC L c) = (step M c).map (mirC L) := by
  have hr := read_mir c hl hh
  unfold step
  rw [hr]
  simp only [mirM, mirC, mirCell_mirCell]
  rcases hδ : M.δ c.state (DLBAParity.read c) with _ | ⟨q, a, d⟩
  · simp
  · by_cases h0 : c.head = 0
    · have rc : DLBAParity.read c = .lend := by simp [DLBAParity.read, h0]
      rw [rc]
      cases a <;> cases d <;> simp [mirCell, mirDir, h0, hl]
      simp [mirC]
    · by_cases hn : c.head = L + 1
      · have rc : DLBAParity.read c = .rend := by simp [DLBAParity.read, hn, hl]
        rw [rc]
        cases a <;> cases d <;> simp [mirCell, mirDir, hn, hl]
        simp [mirC]
      · obtain ⟨b, hb⟩ := exists_get c.tape (c.head - 1) (by omega)
        have rc : DLBAParity.read c = .work b := read_work c b h0 hb
        rw [rc]
        rcases a with _ | w | _ <;> cases d <;> simp [mirCell, mirDir, h0, hn, hl]
        all_goals (have ht : (c.tape.set (c.head - 1) w).reverse = c.tape.reverse.set (L + 1 - c.head - 1) w := (by
          rw [reverse_set _ _ _ (by omega), hl, show L - 1 - (c.head - 1) = L + 1 - c.head - 1 by omega]))
        · refine ⟨by omega, ?_⟩
          simp only [mirC, List.length_set, hl, ht]
          congr 1; omega
        · have e1 : L + 1 - c.head ≠ 0 := by omega
          have e2 : c.head ≤ L := by omega
          simp only [e1, e2, mirC, ht, ite_false, ite_true, if_false, if_true]
          congr 2

end ChampStab

/-! T4 — L10 transfer through the mirror, L11 the uniform bound. -/
namespace ChampStab
open DLBAParity DP017
variable {L : Nat} [PosL L]

def mf {n : Nat} : (Fin n × Cell × Dir) → (Fin n × Cell × Dir) := fun x => (x.1, mirCell x.2.1, mirDir x.2.2)

theorem rawR_map {n : Nat} (o : Option (Fin n × Cell × Dir)) : rawR (o.map mf) = rawL o := by
  rcases o with _ | ⟨q, a, d⟩
  · rfl
  · cases a <;> cases d <;> rfl

theorem rawL_map {n : Nat} (o : Option (Fin n × Cell × Dir)) : rawL (o.map mf) = rawR o := by
  rcases o with _ | ⟨q, a, d⟩
  · rfl
  · cases a <;> cases d <;> rfl

theorem resR_mir {n : Nat} (M : Machine n) (e : Nat) : resR (mirM M) e = resL M e := by
  unfold resR resL
  split
  · exact rawR_map _
  · rfl

theorem resL_mir {n : Nat} (M : Machine n) (e : Nat) : resL (mirM M) e = resR M e := by
  unfold resR resL
  split
  · exact rawL_map _
  · rfl

theorem sigR_mir {n : Nat} (M : Machine n) : sigR (mirM M) = sigL M := by
  funext k; unfold sigR sigL; simp only [resR_mir]

theorem sigL_mir {n : Nat} (M : Machine n) : sigL (mirM M) = sigR M := by
  funext k; unfold sigR sigL; simp only [resL_mir]

theorem bal_mir {n : Nat} (M : Machine n) (hb : Balanced M) : Balanced (mirM M) := by
  unfold Balanced nR nL at *; rw [sigR_mir, sigL_mir]; exact ⟨hb.2, hb.1⟩

theorem pure_mir {n : Nat} (M : Machine n) (hp : ∀ s, s < n → Pure M s) : ∀ s, s < n → Pure (mirM M) s := by
  intro s hs; unfold Pure; rw [sigR_mir, sigL_mir]
  rcases hp s hs with h | h
  · right; exact ⟨h.2, h.1⟩
  · left; exact ⟨h.2, h.1⟩

theorem inV_mir {n : Nat} (M : Machine n) (c : Config n) (hc : InV M L c) : InV (mirM M) L (mirC L c) := by
  refine ⟨by simp [mirC, hc.1], ?_⟩
  unfold isRst isLst; rw [sigR_mir, sigL_mir]
  simp only [mirC]
  rcases hc.2 with h | h | h
  · left; omega
  · right; right; exact ⟨by omega, h.2.2, h.2.1⟩
  · right; left; exact ⟨by omega, h.2.2, h.2.1⟩

theorem mirC_inj {n : Nat} (c c' : Config n) (h1 : c.head ≤ L + 1) (h2 : c'.head ≤ L + 1)
    (e : mirC L c = mirC L c') : c = c' := by
  simp only [mirC, Config.mk.injEq, List.reverse_inj] at e
  obtain ⟨a, b, d⟩ := e
  cases c; cases c'; simp_all; omega

theorem inV_head {n : Nat} (M : Machine n) (c : Config n) (hc : InV M L c) : c.head ≤ L + 1 := by
  rcases hc.2 with h | h | h <;> omega

theorem isRun_mir {n : Nat} (M : Machine n) (cfg : Nat → Config n) (t : Nat) (hr : IsRun M L cfg t) :
    IsRun (mirM M) L (fun i => mirC L (cfg i)) t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hv := hr.inV i (by omega)
    rw [step_mir M _ hv.1 (inV_head M _ hv), hr.step_ok i hi]; rfl
  · have hv := hr.inV t (Nat.le_refl _)
    rw [step_mir M _ hv.1 (inV_head M _ hv), hr.halt]; rfl
  · intro i hi; exact inV_mir M _ (hr.inV i hi)
  · intro i j hij hj e
    exact hr.norep i j hij hj (mirC_inj _ _ (inV_head M _ (hr.inV i (by omega))) (inV_head M _ (hr.inV j hj)) e)

/-- The core of T4: any halting run of an RC machine inside `V'`. -/
theorem t4_run {n : Nat} (M : Machine n) (hn : 3 ≤ L) (hn4 : 4 ≤ n) (hb : Balanced M) (hp : ∀ s, s < n → Pure M s)
    (cfg : Nat → Config n) (t : Nat) (hr : IsRun M L cfg t) :
    t + 1 + 4 * 2 ^ L ≤ n * ((L + 1) * 2 ^ L) + 2 * L + 4 := by
  have hv := hr.inV t (Nat.le_refl _)
  rcases sink_marker M hb _ hv hr.halt with h0 | h1
  · exact t4_left M hn hn4 hb hp cfg t hr h0
  · exact t4_left (mirM M) hn hn4 (bal_mir M hb) (pure_mir M hp) _ t (isRun_mir M cfg t hr)
      (by simp [mirC, h1])

omit [PosL L] in
theorem arith_t4L (n t : Nat) (hn4 : 4 ≤ n)
    (h : t + 1 + 4 * 2 ^ L ≤ n * ((L + 1) * 2 ^ L) + 2 * L + 4) :
    t ≤ (n * L + n - 4) * 2 ^ L + 2 * L + 3 := by
  have e1 : n * ((L + 1) * 2 ^ L) = (n * L + n) * 2 ^ L := by
    rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
  have e2 : (n * L + n - 4) * 2 ^ L + 4 * 2 ^ L = (n * L + n) * 2 ^ L := by
    rw [← Nat.add_mul]; congr 1; omega
  omega

/-- **T4 on a tape of `L` cells.** An RC machine (balanced, every state pure) with `n ≥ 4` states,
started on a work cell of a tape of `L ≥ 3` cells, that halts after `t` steps, has
`t ≤ (nL + n - 4)·2^L + 2L + 3` (halting on either marker). -/
theorem t4_uniformL {n : Nat} (M : Machine n) (hn : 3 ≤ L) (hn4 : 4 ≤ n) (hb : Balanced M)
    (hp : ∀ s, s < n → Pure M s)
    (c0 : Config n) (hl : c0.tape.length = L) (h1 : 1 ≤ c0.head) (h2 : c0.head ≤ L) (t : Nat)
    (hh : HaltsAt M c0 t) : t ≤ (n * L + n - 4) * 2 ^ L + 2 * L + 3 :=
  arith_t4L n t hn4 (t4_run M hn hn4 hb hp _ t (isRun_of M hp c0 t ⟨hl, Or.inl ⟨h1, h2⟩⟩ hh))

end ChampStab

namespace ChampStab
open DLBAParity DP017

theorem t4_bbL (n L : Nat) (h : 0 < n) (hn : 3 ≤ L) (hn4 : 4 ≤ n) (M : Machine n) (hb : Balanced M)
    (hp : ∀ s, s < n → Pure M s) (t : Nat) (hh : HaltsAt M (bbStartL n L h) t) :
    t ≤ (n * L + n - 4) * 2 ^ L + 2 * L + 3 :=
  haveI : PosL L := ⟨by omega⟩
  t4_uniformL M hn hn4 hb hp _ (by simp [bbStartL]) (by simp [bbStartL]) (by simp [bbStartL]; omega) t hh

end ChampStab
