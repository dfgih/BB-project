import MixPath
namespace BB.Cut.Mix.N56B
open Pairs.Instr (total)
def machine : TM
  | 0, 0 => some ⟨3,.R,some 4⟩
  | 0, 1 => some ⟨4,.L,some 0⟩
  | 0, 2 => some ⟨5,.L,some 0⟩
  | 0, 3 => some ⟨0,.R,some 1⟩
  | 0, 4 => some ⟨4,.L,some 0⟩
  | 0, 5 => some ⟨1,.R,some 4⟩
  | 1, 0 => some ⟨2,.R,some 3⟩
  | 1, 1 => some ⟨5,.L,some 2⟩
  | 1, 2 => some ⟨5,.R,some 1⟩
  | 1, 3 => some ⟨3,.L,some 2⟩
  | 1, 4 => some ⟨4,.R,some 1⟩
  | 1, 5 => some ⟨2,.R,some 1⟩
  | 2, 0 => some ⟨3,.R,some 4⟩
  | 2, 1 => some ⟨4,.R,some 1⟩
  | 2, 2 => some ⟨5,.L,some 2⟩
  | 2, 3 => some ⟨1,.L,some 2⟩
  | 2, 4 => some ⟨4,.L,some 2⟩
  | 2, 5 => some ⟨5,.R,some 4⟩
  | 3, 0 => some ⟨3,.L,some 0⟩
  | 3, 1 => some ⟨4,.L,some 0⟩
  | 3, 2 => some ⟨5,.R,some 2⟩
  | 3, 3 => some ⟨3,.L,some 0⟩
  | 3, 4 => some ⟨4,.R,some 3⟩
  | 3, 5 => some ⟨2,.R,some 3⟩
  | 4, 0 => some ⟨2,.L,some 1⟩
  | 4, 1 => some ⟨0,.L,some 2⟩
  | 4, 2 => some ⟨1,.R,none⟩
  | 4, 3 => some ⟨1,.L,some 4⟩
  | 4, 4 => some ⟨5,.R,some 3⟩
  | 4, 5 => some ⟨0,.R,some 1⟩
  | _,_ => none
def labels : Label := ⟨1,2,3,0,4⟩
def dye : Dye := ⟨⟨4,2,5,0,5⟩,1⟩
def word : W := [true,false,true,false] ++ List.replicate 17 true ++ [false,true]
def enter := frame labels dye [2] word 0
def defined := total ((List.range 5).map fun i =>
  total ((List.range 6).map fun x => if (machine i x).isSome then 1 else 0))
def work := total ((List.range 5).map fun i =>
  total ((List.range 6).map fun x => if ((machine i x).bind Action.next).isSome then 1 else 0))
theorem core : Core machine labels dye := by constructor <;> rfl
theorem bright : Bright dye := by constructor <;> decide
theorem starts : One.Starts word := ⟨_,rfl⟩
theorem valid : ValidTM 5 6 machine := by
  have small : ∀ i,i<5 → i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by intros; omega
  constructor
  · intro q x hq hx
    have a : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 := by omega
    rcases small q hq with rfl|rfl|rfl|rfl|rfl <;> rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [machine]
  · intro q x h
    by_cases p : q<5
    · obtain ⟨a,rfl⟩ : ∃ a,x=a+6 := ⟨x-6,by omega⟩
      rcases small q p with rfl|rfl|rfl|rfl|rfl <;> rfl
    · obtain ⟨a,rfl⟩ : ∃ a,q=a+5 := ⟨q-5,by omega⟩
      rfl
theorem budget : ValidTM 5 6 machine ∧ defined=30 ∧ work=29 := ⟨valid,rfl,rfl⟩

set_option maxRecDepth 10000
def cfg150 := R 2 [3, 3, 3, 3, 3, 5, 0, 3, 3, 2, 2] [0, 5]
theorem step150 : Reaches machine initConfig cfg150 150 := by rfl
def cfg300 := R 1 [0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 4, 0, 1, 3, 1, 5, 2] []
theorem step300 : Reaches machine cfg150 cfg300 150 := by rfl
theorem to300 : Reaches machine initConfig cfg300 300 := reaches_trans step150 step300
def cfg450 := R 0 [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 3, 1, 5, 2] [1, 4, 4, 5, 4]
theorem step450 : Reaches machine cfg300 cfg450 150 := by rfl
theorem to450 : Reaches machine initConfig cfg450 450 := reaches_trans to300 step450
def cfg600 := R 0 [4, 4, 4, 4, 4, 4, 4, 4, 5, 1, 1, 1, 3, 1, 3, 1, 5, 2] [4, 4, 4, 4, 4, 5, 4, 3]
theorem step600 : Reaches machine cfg450 cfg600 150 := by rfl
theorem to600 : Reaches machine initConfig cfg600 600 := reaches_trans to450 step600
def cfg750 := R 3 [4, 4, 4, 4, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 3, 1, 5, 2] [4, 4, 4, 5, 4, 3]
theorem step750 : Reaches machine cfg600 cfg750 150 := by rfl
theorem to750 : Reaches machine initConfig cfg750 750 := reaches_trans to600 step750
theorem step866 : Reaches machine cfg750 enter 116 := by rfl
theorem to866 : Reaches machine initConfig enter 866 := reaches_trans to750 step866
theorem boot : Reaches machine initConfig enter 866 := to866

end BB.Cut.Mix.N56B
