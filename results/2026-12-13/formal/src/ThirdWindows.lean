import ThirdSeed
namespace BB.Seventeen.Three
open Compressed66 (score)

def Window (tm : TM) (n k lo hi : Nat) :=
  Budget tm 5 n ∧ Result tm (fall Z k 1) ∧ J lo≤J (k-1) ∧
  J (k-1)<fall Z k 1 ∧ 2*fall Z k 1+6<J k ∧ J k≤J hi

theorem join {tm : TM} {n k lo hi : Nat}
    (h : Budget tm 5 n ∧ Result tm (fall Z (k+1) 1))
    (a : 16≤lo) (b : lo≤k) (c : k+1≤hi) :
    Window tm n (k+1) lo hi := by
  have e : 16≤k+1 := Nat.le_trans a (Nat.le_trans b (Nat.le_succ _))
  exact ⟨h.1,h.2,stepRank _ _ b,above k,narrow _ e,stepRank _ _ c⟩

end BB.Seventeen.Three
