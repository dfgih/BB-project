import DLBAProofs.N4Bound
import DLBAProofs.N4Cert1
import DLBAProofs.N4Cert2
import DLBAProofs.N4Cert3
import DLBAProofs.N4Cert4
/-! The certificate files cover exactly `allJobs`, in order. -/
namespace N4C

deriving instance DecidableEq for Job

theorem allJobs_eq : allJobs = (pack1 ++ pack2 ++ pack3 ++ pack4).map Prod.fst := by decide +kernel

end N4C

/-!
# n = 4: every right-marker halt takes at most 266 steps; the n = 4 case of DP-018
-/
namespace N4C
open DLBAParity DP017 Stab

/-- every job of the open part has an accepted certificate -/
theorem allJobs_cert (j : Job) (hj : j ∈ allJobs) : ∃ cert, checkJob1 j cert = true := by
  rw [allJobs_eq] at hj
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
  refine ⟨p.2, ?_⟩
  have hall : (pack1 ++ pack2 ++ pack3 ++ pack4).all (fun p => checkJob1 p.1 p.2) = true := by
    simp only [List.all_append, pack1_ok, pack2_ok, pack3_ok, pack4_ok, Bool.and_self]
  exact (List.all_eq_true.mp hall) p hp

theorem pure_dec (M : Machine 4) : (∀ s, s < 4 → Pure M s) ∨ (∃ s, s < 4 ∧ ¬ Pure M s) := by
  by_cases h : ∃ s, s < 4 ∧ ¬ Pure M s
  · exact Or.inr h
  · left; intro s hs
    exact Classical.byContradiction (fun hp => h ⟨s, hs, hp⟩)

/-- **n = 4, right marker**: every 4-state machine halting on the right marker (cell 5) from the
blank start has `t ≤ 266`. -/
theorem right4 (h : 0 < 4) (M : Machine 4) (t : Nat) (hh : HaltsAtCell M (bbStart 4 h) t 5) : t ≤ 266 := by
  obtain ⟨c, hr, hs, hp⟩ := hh
  have hha : HaltsAt M (bbStart 4 h) t := ⟨c, hr, hs⟩
  have hcfg : cfgOf M (bbStart 4 h) t = c := by simp [cfgOf, hr]
  have hR : (cfgOf M (bbStart 4 h) t).head = 5 := by rw [hcfg]; exact hp
  have R := runCtx M t hha hR
  have hev := T_even M t R
  by_cases hbal : Balanced M
  · rcases pure_dec M with hpure | himp
    · have := t4_bb 4 h (by decide) M hbal hpure t hha
      simp only [show (4 * 4 + 4 - 4) * 2 ^ 4 + 2 * 4 + 3 = 267 by rfl] at this
      omega
    · by_cases hW : sumTo (Wq M) 4 ≤ 4
      · -- the open part: certificates
        let X := c.state
        have hXpr : 1 ≤ pr (sigR M) X.val := by
          have h5 := marker5_sig M t R
          rw [hcfg] at h5
          exact pr_pos _ _ _ (bit_lt _ _) h5
        obtain ⟨M', X', j, hj, hjob, hjX, hbal', htr⟩ := cover M hbal himp hW X hXpr
        obtain ⟨c', hr', hs', hp', hX'⟩ := htr t ⟨c, hr, hs, hp, rfl⟩
        obtain ⟨cert, hc⟩ := allJobs_cert j hj
        have hha' : HaltsAt M' (bbStart 4 (by decide)) t := ⟨c', hr', hs'⟩
        have hcfg' : cfgOf M' (bbStart 4 (by decide)) t = c' := by simp [cfgOf, hr']
        exact checkJob1_sound M' j cert hc hjob hbal' t hha' (by rw [hcfg']; exact hp')
          (by rw [hcfg', hX', hjX])
      · have := t5_gen 4 h (by decide) M t hbal hha
        simp only [show (2 : Nat) ^ 4 = 16 by rfl, show (4 - 2) * 2 ^ (4 - 2) = 8 by rfl,
          show 4 * (4 + 1) * 16 + 1 = 321 by rfl] at this
        omega
  · have := right_unbal4 h M t hbal hha hR; omega

/-- **DP-018, n = 4 case**: every right-marker halt at n = 4 is beaten by `champion4` (267 steps). -/
theorem rightEnd_4 (h : 0 < 4) (M : Machine 4) (t : Nat) (hh : HaltsAtCell M (bbStart 4 h) t (4 + 1)) :
    ∃ (M' : Machine 4) (t' : Nat), HaltsAt M' (bbStart 4 h) t' ∧ t < t' :=
  ⟨champion4, 267, champion4_halts, by have := right4 h M t hh; omega⟩

end N4C
