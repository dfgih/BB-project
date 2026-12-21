import ShiftPath
namespace BB.Cut.P57B
open Pairs.Instr (total)
def machine : TM
  | 0, 0 => some ⟨0,.R,some 4⟩
  | 0, 1 => some ⟨5,.L,some 0⟩
  | 0, 2 => some ⟨5,.R,some 1⟩
  | 0, 3 => some ⟨1,.L,some 0⟩
  | 0, 4 => some ⟨3,.R,some 4⟩
  | 0, 5 => some ⟨4,.L,some 0⟩
  | 0, 6 => some ⟨6,.R,some 4⟩
  | 1, 0 => some ⟨1,.R,some 2⟩
  | 1, 1 => some ⟨5,.L,some 0⟩
  | 1, 3 => some ⟨3,.L,some 0⟩
  | 1, 4 => some ⟨5,.R,some 1⟩
  | 1, 5 => some ⟨1,.R,some 1⟩
  | 1, 6 => some ⟨1,.L,some 3⟩
  | 2, 0 => some ⟨3,.L,some 3⟩
  | 2, 1 => some ⟨4,.L,some 3⟩
  | 2, 2 => some ⟨6,.R,some 3⟩
  | 2, 3 => some ⟨3,.L,some 3⟩
  | 2, 4 => some ⟨5,.R,some 2⟩
  | 2, 5 => some ⟨1,.R,some 2⟩
  | 2, 6 => some ⟨3,.R,some 4⟩
  | 3, 0 => some ⟨0,.R,some 0⟩
  | 3, 1 => some ⟨5,.L,some 3⟩
  | 3, 2 => some ⟨4,.L,some 3⟩
  | 3, 3 => some ⟨4,.R,some 1⟩
  | 3, 4 => some ⟨3,.R,some 4⟩
  | 3, 5 => some ⟨4,.L,some 3⟩
  | 3, 6 => some ⟨2,.R,some 4⟩
  | 4, 0 => some ⟨4,.L,some 2⟩
  | 4, 1 => some ⟨2,.L,some 1⟩
  | 4, 2 => some ⟨0,.L,some 0⟩
  | 4, 3 => some ⟨1,.L,some 4⟩
  | 4, 4 => some ⟨6,.R,some 2⟩
  | 4, 5 => some ⟨4,.R,some 1⟩
  | 4, 6 => some ⟨1,.R,none⟩
  | _,_ => none
def labels : Label := ⟨1,0,2,3,4⟩
def dye (w : Nat) : Shift.Dye := ⟨5,1,6,4,w⟩
def word : W := [true,false] ++ List.replicate 27 true
def enter := Shift.frame labels (dye 0) word 0
def port := R 4 [6,2] (0::rep 26 1 [])
def defined := total ((List.range 5).map fun i =>
  total ((List.range 7).map fun x => if (machine i x).isSome then 1 else 0))
def work := total ((List.range 5).map fun i =>
  total ((List.range 7).map fun x => if ((machine i x).bind Action.next).isSome then 1 else 0))
theorem core : Shift.Core machine labels (dye 0) := by constructor <;> rfl
theorem warmCore : Shift.Core machine labels (dye 6) := by constructor <;> rfl
theorem bright (w : Nat) : Shift.Bright (dye w) := by constructor <;> simp [dye]
theorem starts : One.Starts word := ⟨_,rfl⟩
theorem valid : ValidTM 5 7 machine := by
  have small : ∀ i,i<5 → i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by intros; omega
  constructor
  · intro q x hq hx
    have a : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by omega
    rcases small q hq with rfl|rfl|rfl|rfl|rfl <;>
      rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [machine]
  · intro q x h
    by_cases p : q<5
    · obtain ⟨a,rfl⟩ : ∃ a,x=a+7 := ⟨x-7,by omega⟩
      rcases small q p with rfl|rfl|rfl|rfl|rfl <;> rfl
    · obtain ⟨a,rfl⟩ : ∃ a,q=a+5 := ⟨q-5,by omega⟩
      rfl
theorem budget : ValidTM 5 7 machine ∧ defined=34 ∧ work=33 := ⟨valid,rfl,rfl⟩

set_option maxRecDepth 10000
def cfg120 := R 4 [2, 3, 2, 1] [5, 5, 4, 4]
theorem step120 : Reaches machine initConfig cfg120 120 := by rfl
def cfg240 := R 4 [2, 3] [5, 4, 5, 5, 4, 5, 3, 1, 1]
theorem step240 : Reaches machine cfg120 cfg240 120 := by rfl
theorem to240 : Reaches machine initConfig cfg240 240 := reaches_trans step120 step240
def cfg360 := R 2 [1, 6, 3, 3, 2, 6, 2] [1, 1, 1, 1, 1]
theorem step360 : Reaches machine cfg240 cfg360 120 := by rfl
theorem to360 : Reaches machine initConfig cfg360 360 := reaches_trans to240 step360
def cfg480 := R 3 [2, 3, 2, 6, 2] [6, 5, 4, 5, 4, 5, 5, 4, 4, 3]
theorem step480 : Reaches machine cfg360 cfg480 120 := by rfl
theorem to480 : Reaches machine initConfig cfg480 480 := reaches_trans to360 step480
def cfg600 := R 4 [2, 3, 2, 3, 3, 2, 3, 2, 3, 2, 2, 3, 2, 6, 2] [5, 3]
theorem step600 : Reaches machine cfg480 cfg600 120 := by rfl
theorem to600 : Reaches machine initConfig cfg600 600 := reaches_trans to480 step600
def cfg604 := R 4 [2, 3, 2, 3, 3, 2, 3, 2, 3, 2, 2, 3, 2, 6, 2] [3, 1]
theorem step604 : Reaches machine cfg600 cfg604 4 := by rfl
theorem to604 : Reaches machine initConfig cfg604 604 := reaches_trans to600 step604

end BB.Cut.P57B
