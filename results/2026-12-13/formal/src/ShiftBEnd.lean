import ShiftPath
import ShiftB
namespace BB.Cut
open Shift (Dye)
open Pairs.Instr (Stops)
open Compressed66 (score)

namespace ShiftB

def colors : Dye := ⟨6,5,4,1,4⟩

theorem core : Shift.Core machine labels colors := by constructor <;> rfl
theorem bright : Shift.Bright colors := by constructor <;> decide
theorem entry : Reaches machine initConfig (Shift.frame labels colors word 1) 3190 := boot

theorem result {z : Nat} (p : Path word 1 z) :
    ∃ j t, z=j+1 ∧ Stops machine (3190+t) (Shift.terminal labels colors j) ∧
    score (Shift.terminal labels colors j)=z+1 ∧ z+1≤3190+t := by
  obtain ⟨j,t,u,r,e,h⟩ := Shift.conditional core bright entry starts budget.2.2.2 p
  have d : score (Shift.terminal labels colors j)=z+1 := e
  exact ⟨j,t,u,r,d,Nat.le_trans (Nat.le_of_eq d.symm) h⟩

end ShiftB

end BB.Cut
#print axioms BB.Cut.ShiftB.budget
#print axioms BB.Cut.ShiftB.result
