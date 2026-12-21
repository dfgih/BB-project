import CrossWindow
namespace BB.Cross
open Compressed66
def Window (tm : TM) (c : Config) (u j : Nat) :=
  ∃ t,Reaches tm initConfig c t ∧ HaltsIn tm initConfig t ∧
    2*fOmegaMul 1 2 u ≤ 2*iter W j u ∧ 2*iter W j u < score c ∧
    score c < iter W (j+1) u ∧ score c ≤ t

theorem closeWindow {tm : TM} {c : Config} {u j v d : Nat} (hd : 0<d)
    (lower : 2*fOmegaMul 1 2 u ≤ 2*iter W j u ∧ 2*iter W j u ≤ v)
    (upper : score c < iter W (j+1) u)
    (stop : ∃ t,Reaches tm initConfig c t ∧ HaltsIn tm initConfig t ∧ score c=v+d ∧ v+d≤t) :
    Window tm c u j := by
  obtain ⟨t,a,b,e,s⟩ := stop
  exact ⟨t,a,b,lower.1,Nat.lt_of_le_of_lt lower.2 (by omega),upper,by omega⟩

theorem interval :
    Window machine (final V) n (m-2) := by
    apply closeWindow (show 0<2 by decide) growth _ stops
    have e (x y : Nat) (p : 2*y+2≤x) : x-2+1=x-1 := by omega
    rw [e m n reserve]
    exact scoreUpper.2
end BB.Cross
#print axioms BB.Cross.stops
#print axioms BB.Cross.interval
