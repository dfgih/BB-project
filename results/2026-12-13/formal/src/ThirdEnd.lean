import ThirdCore
import Tables17
namespace BB.Seventeen.Three
open Pairs (Run)
open Pairs.Instr (paid Stops stopOfRun)
open Compressed66

theorem points (v : Nat) : score (goal v [])=2*v+6 := by
  change 0+1+(1+count (rep (2*v+3) 1 [3]))=_
  rw [countRep (by decide : 1≠0)]
  simp [count]
  omega

def Result (tm : TM) (v : Nat) :=
  ∃ t, Stops tm t (goal v []) ∧ score (goal v [])=2*v+6 ∧ 2*v+6≤t

theorem conclude {tm c n v} (a : Reaches tm initConfig c n)
    (g : Run tm c (goal v [])) (e : tm E 5 = none) : Result tm v := by
  have b : paid tm (goal v [])=none := by simp [paid,goal,L,Pairs.left,e]
  obtain ⟨t,d⟩ := g
  obtain ⟨p,q⟩ := stopOfRun (reaches_trans a d) (by exact nofun) b
  exact ⟨_,p,points _,Nat.le_trans (Nat.le_of_eq (points _).symm) q⟩

end BB.Seventeen.Three
