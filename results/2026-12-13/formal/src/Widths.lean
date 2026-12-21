import Route
import N56BEnd
import P57Result
namespace BB.Cut.Route
open Dyck (Forest)
open Compressed66 (score)

/-- Parameter n is the first height above zero, width label n+2. -/
def init (n : Nat) : W := [true,false] ++ List.replicate (n+1) true
def Width (j y : Nat) := 2≤j ∧ ∃ z, Path (init (j-2)) 0 z ∧ y=z+1

theorem zeroCopy (n : Nat) (p : Forest) :
    Copied (periodOf n p) 0 (periodOf n p ++ [false]) := by
  let r := List.replicate (n+1) true ++ Dyck.enc p ++ [false,true]
  exact copyClose (v:=periodOf n p) (a:=[]) (b:=r) (List.append_nil _) (by simp [periodOf,segment])

theorem oneCopy (n : Nat) (p : Forest) :
    Copied (periodOf n p) 1 (periodOf n p ++ [false]) := by
  let r := List.replicate n true ++ Dyck.enc p ++ [false,true] ++ [false]
  have e : periodOf n p ++ [false] = [false] ++ true :: r := by
    simp [r,periodOf,segment,List.replicate_succ]
  rw [e]
  exact copyOpen (a:=[false]) e (by simp [periodOf,segment])

theorem together (u : W) (n : Nat) (p : Forest) (z : Nat) :
    Path ((u++segment n p)++[true]) 0 z ↔ Path ((u++segment n p)++[true]) 1 z := by
  have a := Next.child u n p 0 (zeroCopy n p)
  have b := Next.child u n p 1 (oneCopy n p)
  exact ⟨fun h => .step b (after a h),fun h => .step a (after b h)⟩

theorem n56b {z} (p : Path (init 17) 0 z) : Path Mix.N56B.word 0 (z+2) := by
  let r := [true] ++ periodOf 16 .nil
  have a := after (Next.child [true] 16 .nil 0 (zeroCopy 16 .nil)) p
  have b := after (.close r 0) a
  exact oneRoot ((together [true] 15 (.snoc .nil .nil) z).mpr b)

theorem score56b {y} (h : Width 19 y) :
    ∃ t, Reaches Mix.N56B.machine initConfig (Mix.N56B.last (y+1)) t ∧
      HaltsIn Mix.N56B.machine initConfig t ∧
      score (Mix.N56B.last (y+1))=y+8 ∧ y+8≤t := by
  obtain ⟨_,z,p,rfl⟩ := h
  obtain ⟨_,_,_,_,r,a,b,c⟩ := Mix.N56B.conditional (n56b p)
  exact ⟨_,r,a,b,c⟩

theorem score57b {y} (h : Width 28 y) :
    ∃ t c, Reaches P57B.machine initConfig c t ∧ HaltsIn P57B.machine initConfig t ∧
      score c=y+2 ∧ y+2≤t := by
  obtain ⟨_,z,p,rfl⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,r,a,b,c⟩ := P57B.conditional p
  exact ⟨_,_,r,a,b,c⟩
end BB.Cut.Route
#print axioms BB.Cut.Route.score56b
#print axioms BB.Cut.Mix.N56B.conditional
#print axioms BB.Cut.Route.score57b
#print axioms BB.Cut.P57B.conditional
