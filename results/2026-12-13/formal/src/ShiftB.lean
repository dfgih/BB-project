import OnePath
namespace BB.Cut.ShiftB
/- 5RB3RE4LA1RB2RE5LA4LA_5RD5LC---3LC6RB5RB---_4RA3RE6RB1LC4RE5LC4LC_3LA4LA---3LA6RD5RD---_------0LC1LE4RD1RB--- -/
def machine : TM
  | 0, 0 => some ⟨5,.R,some 1⟩
  | 0, 1 => some ⟨3,.R,some 4⟩
  | 0, 2 => some ⟨4,.L,some 0⟩
  | 0, 3 => some ⟨1,.R,some 1⟩
  | 0, 4 => some ⟨2,.R,some 4⟩
  | 0, 5 => some ⟨5,.L,some 0⟩
  | 0, 6 => some ⟨4,.L,some 0⟩
  | 1, 0 => some ⟨5,.R,some 3⟩
  | 1, 1 => some ⟨5,.L,some 2⟩
  | 1, 3 => some ⟨3,.L,some 2⟩
  | 1, 4 => some ⟨6,.R,some 1⟩
  | 1, 5 => some ⟨5,.R,some 1⟩
  | 2, 0 => some ⟨4,.R,some 0⟩
  | 2, 1 => some ⟨3,.R,some 4⟩
  | 2, 2 => some ⟨6,.R,some 1⟩
  | 2, 3 => some ⟨1,.L,some 2⟩
  | 2, 4 => some ⟨4,.R,some 4⟩
  | 2, 5 => some ⟨5,.L,some 2⟩
  | 2, 6 => some ⟨4,.L,some 2⟩
  | 3, 0 => some ⟨3,.L,some 0⟩
  | 3, 1 => some ⟨4,.L,some 0⟩
  | 3, 3 => some ⟨3,.L,some 0⟩
  | 3, 4 => some ⟨6,.R,some 3⟩
  | 3, 5 => some ⟨5,.R,some 3⟩
  | 4, 2 => some ⟨0,.L,some 2⟩
  | 4, 3 => some ⟨1,.L,some 4⟩
  | 4, 4 => some ⟨4,.R,some 3⟩
  | 4, 5 => some ⟨1,.R,some 1⟩
  | _,_ => none
def labels : Label := ⟨1,2,3,0,4⟩

theorem valid : ValidTM 5 7 machine := by
  have small : ∀ q, q<5 → q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 := by intros; omega
  constructor
  · intro q x hq hx
    have sx : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by omega
    rcases small q hq with rfl|rfl|rfl|rfl|rfl <;>
      rcases sx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [machine]
  · intro q x h
    by_cases hq : q<5
    · obtain ⟨z,rfl⟩ : ∃ z,x=z+7 := ⟨x-7,by omega⟩
      rcases small q hq with rfl|rfl|rfl|rfl|rfl <;> rfl
    · obtain ⟨z,rfl⟩ : ∃ z,q=z+5 := ⟨q-5,by omega⟩
      rfl
def defined := Pairs.Instr.total ((List.range 5).map fun i =>
  Pairs.Instr.total ((List.range 7).map fun x => if (machine i x).isSome then 1 else 0))

theorem budget : ValidTM 5 7 machine ∧ defined=28 ∧ commands machine=28 ∧ machine labels.H 0=none := ⟨valid,rfl,rfl,rfl⟩
def cfg180 : Config := ⟨some 2,[6, 6, 6, 6, 6, 6, 6, 5, 1, 2],5,[4, 5, 3]⟩
theorem at180 : Reaches machine initConfig cfg180 180 := by rfl
def cfg360 : Config := ⟨some 1,[6, 6, 6, 6, 6, 1, 3, 2],4,[4, 5, 5, 4, 1]⟩
theorem at360 : Reaches machine cfg180 cfg360 180 := by rfl
def cfg540 : Config := ⟨some 1,[5, 5, 6, 6, 6, 2, 2, 2, 2, 3, 3, 2],0,[1, 1]⟩
theorem at540 : Reaches machine cfg360 cfg540 180 := by rfl
def cfg720 : Config := ⟨some 2,[2, 2, 2, 2, 2, 2, 2, 3, 3, 2],1,[5, 5, 4, 5, 3]⟩
theorem at720 : Reaches machine cfg540 cfg720 180 := by rfl
def cfg900 : Config := ⟨some 3,[5, 5, 6, 6, 6, 4, 2, 2, 2, 3, 3, 2],5,[5, 4, 5, 3]⟩
theorem at900 : Reaches machine cfg720 cfg900 180 := by rfl
def cfg1080 : Config := ⟨some 0,[3, 2],3,[4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 4, 1]⟩
theorem at1080 : Reaches machine cfg900 cfg1080 180 := by rfl
def cfg1260 : Config := ⟨some 3,[6, 5, 5, 5, 5, 5, 4, 2, 2, 2, 2, 2, 2, 3, 3, 2],5,[3]⟩
theorem at1260 : Reaches machine cfg1080 cfg1260 180 := by rfl
def cfg1440 : Config := ⟨some 2,[5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 1, 3, 2],5,[5, 4, 5]⟩
theorem at1440 : Reaches machine cfg1260 cfg1440 180 := by rfl
def cfg1620 : Config := ⟨some 0,[5, 5, 5, 5, 5, 5, 4, 2, 2, 2, 2, 2, 2, 3, 3, 2],6,[5, 3]⟩
theorem at1620 : Reaches machine cfg1440 cfg1620 180 := by rfl
def cfg1800 : Config := ⟨some 1,[6, 6, 6, 6, 6, 3, 3, 2],4,[4, 5, 5, 5, 5, 5, 5, 0, 1, 1]⟩
theorem at1800 : Reaches machine cfg1620 cfg1800 180 := by rfl
def cfg1980 : Config := ⟨some 3,[6, 6, 4, 2, 2, 2, 2, 3, 3, 2],5,[5, 5, 5, 5, 5, 5, 4, 5, 3]⟩
theorem at1980 : Reaches machine cfg1800 cfg1980 180 := by rfl
def cfg2160 : Config := ⟨some 1,[6, 6, 2, 2, 2, 2, 2, 3, 3, 2],5,[1, 1, 1, 1, 1, 1, 0, 1, 1]⟩
theorem at2160 : Reaches machine cfg1980 cfg2160 180 := by rfl
def cfg2340 : Config := ⟨some 3,[6, 6, 6, 4, 2, 3, 3, 2, 4],4,[4, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4]⟩
theorem at2340 : Reaches machine cfg2160 cfg2340 180 := by rfl
def cfg2520 : Config := ⟨some 2,[5, 5, 5, 1, 2, 2, 2, 2, 2, 2, 2, 3, 3, 2, 4],5,[5, 5, 5, 4, 4, 3]⟩
theorem at2520 : Reaches machine cfg2340 cfg2520 180 := by rfl
def cfg2700 : Config := ⟨some 2,[6, 2, 2, 2, 2, 3, 3, 2, 4],6,[4, 5, 5, 5, 1, 1, 1, 1, 1, 4, 5, 0, 1, 1]⟩
theorem at2700 : Reaches machine cfg2520 cfg2700 180 := by rfl
def cfg2880 : Config := ⟨some 3,[5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 4, 2, 3, 2, 4],5,[5, 4, 5, 3, 1, 1]⟩
theorem at2880 : Reaches machine cfg2700 cfg2880 180 := by rfl
def cfg3060 : Config := ⟨some 0,[5, 5, 5, 5, 5, 5, 5, 5, 4, 2, 2, 2, 2, 2, 2, 2, 3, 2, 4],6,[5, 3, 1, 1]⟩
theorem at3060 : Reaches machine cfg2880 cfg3060 180 := by rfl
def cfg3190 : Config := ⟨some 4,[3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 2, 4],3,[1, 1]⟩
theorem at3190 : Reaches machine cfg3060 cfg3190 130 := by rfl
def word : W := [true,false,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,true,false,false]
theorem starts : One.Starts word := ⟨_,rfl⟩
theorem sum {n m k : Nat} {c d : Config} (a : Reaches machine initConfig c n) (b : Reaches machine c d m) (e : n+m=k) : Reaches machine initConfig d k := by rw [←e];exact reaches_trans a b
set_option maxRecDepth 12000
theorem boot : Reaches machine initConfig (edge labels (push [4] word) 1) 3190 := by
  have ok360 : Reaches machine initConfig cfg360 360 := sum at180 at360 (by decide)
  have ok540 : Reaches machine initConfig cfg540 540 := sum ok360 at540 (by decide)
  have ok720 : Reaches machine initConfig cfg720 720 := sum ok540 at720 (by decide)
  have ok900 : Reaches machine initConfig cfg900 900 := sum ok720 at900 (by decide)
  have ok1080 : Reaches machine initConfig cfg1080 1080 := sum ok900 at1080 (by decide)
  have ok1260 : Reaches machine initConfig cfg1260 1260 := sum ok1080 at1260 (by decide)
  have ok1440 : Reaches machine initConfig cfg1440 1440 := sum ok1260 at1440 (by decide)
  have ok1620 : Reaches machine initConfig cfg1620 1620 := sum ok1440 at1620 (by decide)
  have ok1800 : Reaches machine initConfig cfg1800 1800 := sum ok1620 at1800 (by decide)
  have ok1980 : Reaches machine initConfig cfg1980 1980 := sum ok1800 at1980 (by decide)
  have ok2160 : Reaches machine initConfig cfg2160 2160 := sum ok1980 at2160 (by decide)
  have ok2340 : Reaches machine initConfig cfg2340 2340 := sum ok2160 at2340 (by decide)
  have ok2520 : Reaches machine initConfig cfg2520 2520 := sum ok2340 at2520 (by decide)
  have ok2700 : Reaches machine initConfig cfg2700 2700 := sum ok2520 at2700 (by decide)
  have ok2880 : Reaches machine initConfig cfg2880 2880 := sum ok2700 at2880 (by decide)
  have ok3060 : Reaches machine initConfig cfg3060 3060 := sum ok2880 at3060 (by decide)
  have ok3190 : Reaches machine initConfig cfg3190 3190 := sum ok3060 at3190 (by decide)
  rw [show edge labels (push [4] word) 1=cfg3190 from rfl]
  exact ok3190

end BB.Cut.ShiftB
