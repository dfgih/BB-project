import Re64QPort
namespace BB.Re64Q
open Eighteen (X Y fall finish start cold endD)
open Compressed66 (score blankScoreLeTime)
open Pairs (Run)

theorem extend (m : Nat) (u v : List Nat) (a : Run machine initConfig (endD m u))
    (b : Run machine (lead (m+1) u) (gate (m+1) v)) :
    ∃ w, w=fall Y (m+1) 0 ∧ Run machine initConfig (endD w v) := by
  have c : Run machine (gate (m+1) v) (X 1 (m+1) 0 (3::v)) := ⟨_,reload _ _⟩
  exact ⟨_,rfl,((a.trans b).trans c).trans (finish core (m+1) 0 v)⟩

def Record (m : Nat) : Prop :=
  ∃ a b c d t,
    a=fall Y (m+1) 0 ∧ b=fall Y (a+1) 0 ∧
    c=fall Y (b+1) 0 ∧ d=fall Y (c+1) 0 ∧
    Reaches machine initConfig (done d) t ∧ (done d).st=none ∧
    score (done d)=d+5 ∧ d+5≤t

theorem drive (m : Nat) (firstRun : Run machine start (endD m [1])) :
    Record m := by
  have bootRun : Run machine initConfig start := ⟨_,loaded⟩
  obtain ⟨a,e1,h1⟩ := extend m [1] [3] (bootRun.trans firstRun) ⟨_,pre1 _⟩
  obtain ⟨b,e2,h2⟩ := extend a [3] [0,3] h1 ⟨_,pre3 _⟩
  obtain ⟨c,e3,h3⟩ := extend b [0,3] [3,3] h2 ⟨_,pre03 _⟩
  obtain ⟨d,e4,t,h4⟩ := extend c [3,3] [2,0,3] h3 ⟨_,pre33 _⟩
  have q := reaches_trans h4 (close d)
  exact ⟨a,b,c,d,t+2,e1,e2,e3,e4,q,rfl,points d,
    Nat.le_trans (Nat.le_of_eq (points d).symm) (blankScoreLeTime q)⟩

theorem accepted : ValidTM 6 4 machine ∧ work=23 ∧ machine 0 2=some ⟨1,.R,none⟩ ∧
    Reaches machine initConfig cold 147 ∧ Reaches machine initConfig mid 174 ∧
    Reaches machine initConfig start 185 ∧ Record (fall Y 11 5) :=
  ⟨valid,rfl,rfl,boot,reaches_trans boot up,loaded,drive (fall Y 11 5) (finish core 11 5 [1])⟩

end BB.Re64Q
#print axioms BB.Re64Q.accepted
