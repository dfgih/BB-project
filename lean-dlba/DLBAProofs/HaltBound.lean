import DLBAParity.Lemmas
/-!
# DP-001 `HaltBound`

A halting run from the busy beaver start takes fewer than `n * (n + 2) * 2 ^ n` steps.

Proof. Along the run, the head stays on cells `0 … n + 1` and the tape keeps length `n`, so
every configuration (state, head, tape) is a number below `n * (n + 2) * 2 ^ n` (state,
head and tape as digits). A halting run never visits a configuration twice: the machine is
deterministic, so a repeat would repeat the whole rest of the run, and the stop would come
twice. So the `t + 1` configurations of a run that halts at `t` are different numbers below
the bound, and the pigeonhole principle gives `t + 1 ≤ n * (n + 2) * 2 ^ n`.

The model is `DLBAParity/Machine.lean` of the OpenBeaver library; the question comes from
opfromthestart (https://github.com/gamer6969795/BB-project).
-/
namespace DLBAParity.Solved
open DLBAParity

/-- Pigeonhole for runs: `t + 1` distinct numbers below `N` force `t < N`. -/
theorem hb_pigeonhole : ∀ (N t : Nat) (g : Nat → Nat),
    (∀ i, i ≤ t → g i < N) → (∀ i j, i ≤ t → j ≤ t → g i = g j → i = j) → t < N := by
  intro N
  induction N with
  | zero =>
    intro t g hlt _
    exact absurd (hlt 0 (Nat.zero_le _)) (Nat.not_lt_zero _)
  | succ N ih =>
    intro t g hlt hinj
    by_cases hex : ∃ i, i ≤ t ∧ g i = N
    · obtain ⟨i0, hi0, hg0⟩ := hex
      cases t with
      | zero => exact Nat.succ_pos N
      | succ t =>
        have hne : ∀ j, j ≤ t + 1 → j ≠ i0 → g j ≠ N := by
          intro j hj hji hgj
          exact hji (hinj j i0 hj hi0 (hgj.trans hg0.symm))
        have key := ih t (fun j => if j < i0 then g j else g (j + 1)) ?_ ?_
        · omega
        · intro j hj
          by_cases hji : j < i0
          · simp only [hji, ite_true]
            have h1 := hlt j (by omega)
            have h2 := hne j (by omega) (by omega)
            omega
          · simp only [hji, ite_false]
            have h1 := hlt (j + 1) (by omega)
            have h2 := hne (j + 1) (by omega) (by omega)
            omega
        · intro i j hi hj hij
          by_cases hii : i < i0 <;> by_cases hjj : j < i0 <;>
            simp only [hii, hjj, ite_true, ite_false] at hij
          · exact hinj i j (by omega) (by omega) hij
          · have := hinj i (j + 1) (by omega) (by omega) hij; omega
          · have := hinj (i + 1) j (by omega) (by omega) hij; omega
          · have := hinj (i + 1) (j + 1) (by omega) (by omega) hij; omega
    · refine Nat.lt_succ_of_lt (ih t g ?_ hinj)
      intro i hi
      have h1 := hlt i hi
      have h2 : g i ≠ N := fun h => hex ⟨i, hi, h⟩
      omega

/-- Mixed-radix digits are unique. -/
theorem hb_mul_add_inj {P A A' x x' : Nat} (hx : x < P) (hx' : x' < P)
    (h : A * P + x = A' * P + x') : A = A' ∧ x = x' := by
  have hA : A = A' := by
    rcases Nat.lt_trichotomy A A' with hlt | heq | hgt
    · exfalso
      have h1 : (A + 1) * P ≤ A' * P := Nat.mul_le_mul_right P hlt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · exact heq
    · exfalso
      have h1 : (A' + 1) * P ≤ A * P := Nat.mul_le_mul_right P hgt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
  subst hA
  exact ⟨rfl, by omega⟩

/-- A work tape read as a binary number. -/
def hbTapeNat : List (Fin 2) → Nat
  | [] => 0
  | a :: l => a.val + 2 * hbTapeNat l

theorem hbTapeNat_lt : ∀ l : List (Fin 2), hbTapeNat l < 2 ^ l.length := by
  intro l
  induction l with
  | nil => simp [hbTapeNat]
  | cons a l ih =>
    simp only [hbTapeNat, List.length_cons, Nat.pow_succ]
    have := a.isLt
    omega

theorem hbTapeNat_inj : ∀ l l' : List (Fin 2), l.length = l'.length →
    hbTapeNat l = hbTapeNat l' → l = l' := by
  intro l
  induction l with
  | nil =>
    intro l' hl _
    cases l' with
    | nil => rfl
    | cons b l' => simp at hl
  | cons a l ih =>
    intro l' hl h
    cases l' with
    | nil => simp at hl
    | cons b l' =>
      simp only [hbTapeNat] at h
      have ha := a.isLt
      have hb := b.isLt
      have h1 : a.val = b.val := by omega
      have h2 : hbTapeNat l = hbTapeNat l' := by omega
      have h3 : a = b := Fin.ext h1
      have h4 : l = l' := ih l' (by simpa using hl) h2
      rw [h3, h4]


theorem hb_step_valid {q : Nat} (M : Machine q) (n : Nat) (c d : Config q)
    (hv : c.tape.length = n ∧ c.head ≤ n + 1) (h : step M c = some d) :
    d.tape.length = n ∧ d.head ≤ n + 1 := by
  obtain ⟨hlen, hhd⟩ := hv
  unfold step at h
  rcases hδ : M.δ c.state (read c) with _ | ⟨q', s, dir⟩
  · simp [hδ] at h
  · simp only [hδ] at h
    split at h
    all_goals (try (simp at h; done))
    all_goals
      rename_i _ _ t ht
      have htl : t.length = c.tape.length := by
        split at ht <;> simp at ht <;> subst ht <;> simp
      split at h <;> simp at h <;> subst h <;> simp [htl, hlen] <;> omega

/-- Configurations of an `n`-cell machine: tape length `n`, head on cells `0 … n + 1`. -/
def HbValid {q : Nat} (n : Nat) (c : Config q) : Prop := c.tape.length = n ∧ c.head ≤ n + 1

theorem hb_run_valid {q : Nat} (M : Machine q) (n : Nat) :
    ∀ (i : Nat) (c e : Config q), HbValid n c → run M i c = some e → HbValid n e := by
  intro i
  induction i with
  | zero =>
    intro c e hc h
    simp only [run, Option.some.injEq] at h
    subst h
    exact hc
  | succ i ih =>
    intro c e hc h
    change (step M c).bind (run M i) = some e at h
    cases hs : step M c with
    | none => simp [hs] at h
    | some d =>
      simp only [hs, Option.bind_some] at h
      exact ih d e (hb_step_valid M n c d hc hs) h

/-- A configuration as a number: state, head and tape as digits. -/
def hbEnc (n : Nat) (c : Config n) : Nat :=
  (c.state.val * (n + 2) + c.head) * 2 ^ n + hbTapeNat c.tape

theorem hb_enc_lt {n : Nat} (c : Config n) (hv : HbValid n c) :
    hbEnc n c < n * (n + 2) * 2 ^ n := by
  obtain ⟨hlen, hhd⟩ := hv
  unfold hbEnc
  have h1 : hbTapeNat c.tape < 2 ^ n := by
    have := hbTapeNat_lt c.tape
    rwa [hlen] at this
  have hs : c.state.val < n := c.state.isLt
  have hA : c.state.val * (n + 2) + c.head < n * (n + 2) := by
    have h2 : (c.state.val + 1) * (n + 2) ≤ n * (n + 2) := Nat.mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  have h3 : (c.state.val * (n + 2) + c.head + 1) * 2 ^ n ≤ n * (n + 2) * 2 ^ n :=
    Nat.mul_le_mul_right _ hA
  rw [Nat.add_mul, Nat.one_mul] at h3
  omega

theorem hb_enc_inj {n : Nat} (c c' : Config n) (hv : HbValid n c) (hv' : HbValid n c')
    (h : hbEnc n c = hbEnc n c') : c = c' := by
  obtain ⟨hlen, hhd⟩ := hv
  obtain ⟨hlen', hhd'⟩ := hv'
  unfold hbEnc at h
  have h1 : hbTapeNat c.tape < 2 ^ n := by
    have := hbTapeNat_lt c.tape
    rwa [hlen] at this
  have h1' : hbTapeNat c'.tape < 2 ^ n := by
    have := hbTapeNat_lt c'.tape
    rwa [hlen'] at this
  obtain ⟨hA, hT⟩ := hb_mul_add_inj h1 h1' h
  obtain ⟨hS, hH⟩ := hb_mul_add_inj (P := n + 2) (by omega) (by omega) hA
  have hT' : c.tape = c'.tape := hbTapeNat_inj _ _ (hlen.trans hlen'.symm) hT
  rcases c with ⟨s, hd, tp⟩
  rcases c' with ⟨s', hd', tp'⟩
  simp only at hS hH hT'
  have hss : s = s' := Fin.ext hS
  subst hss
  subst hH
  subst hT'
  rfl

theorem HaltBound : Targets.HaltBound := by
  intro n hn M t hh
  obtain ⟨c', hrun, hstop⟩ := hh
  have hv0 : HbValid n (bbStart n hn) := by
    refine ⟨by simp [bbStart], ?_⟩
    simp only [bbStart]
    omega
  -- every earlier time is on the run
  have hpre : ∀ i, i ≤ t → ∃ c, run M i (bbStart n hn) = some c := by
    intro i hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [run_add] at hrun
    cases h : run M i (bbStart n hn) with
    | none => simp [h] at hrun
    | some c => exact ⟨c, rfl⟩
  -- a halting run never repeats a configuration
  have hnorepeat : ∀ i j c, i < j → j ≤ t → run M i (bbStart n hn) = some c →
      run M j (bbStart n hn) = some c → False := by
    intro i j c hij hjt hi hj
    obtain ⟨k0, hk0⟩ := Nat.exists_eq_add_of_le hjt
    have h1 : run M (i + k0) (bbStart n hn) = some c' := by
      have e1 : run M (i + k0) (bbStart n hn) = run M k0 c := by
        rw [run_add, hi]; rfl
      have e2 : run M (j + k0) (bbStart n hn) = run M k0 c := by
        rw [run_add, hj]; rfl
      rw [e1, ← e2, ← hk0]
      exact hrun
    have := haltsAt_unique M (bbStart n hn) t (i + k0) ⟨c', hrun, hstop⟩ ⟨c', h1, hstop⟩
    omega
  let g : Nat → Nat := fun i =>
    match run M i (bbStart n hn) with
    | some c => hbEnc n c
    | none => 0
  have hg : ∀ i c, run M i (bbStart n hn) = some c → g i = hbEnc n c := by
    intro i c h
    simp [g, h]
  apply hb_pigeonhole (n * (n + 2) * 2 ^ n) t g
  · intro i hi
    obtain ⟨c, hc⟩ := hpre i hi
    rw [hg i c hc]
    exact hb_enc_lt c (hb_run_valid M n i _ c hv0 hc)
  · intro i j hi hj hij
    obtain ⟨ci, hci⟩ := hpre i hi
    obtain ⟨cj, hcj⟩ := hpre j hj
    rw [hg i ci hci, hg j cj hcj] at hij
    have hceq : ci = cj :=
      hb_enc_inj ci cj (hb_run_valid M n i _ ci hv0 hci) (hb_run_valid M n j _ cj hv0 hcj) hij
    subst hceq
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact (hnorepeat i j ci h hj hci hcj).elim
    · exact h
    · exact (hnorepeat j i ci h hi hcj hci).elim

end DLBAParity.Solved
