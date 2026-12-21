import SplitPath
namespace BB.Cut.Split.N65B
open Pairs.Instr (total)
def machine : TM
  | 0, 0 => some ⟨2,.L,some 5⟩
  | 0, 1 => some ⟨2,.R,some 1⟩
  | 0, 2 => some ⟨2,.R,some 4⟩
  | 0, 3 => some ⟨1,.L,some 0⟩
  | 0, 4 => some ⟨1,.R,none⟩
  | 1, 0 => some ⟨4,.R,some 2⟩
  | 1, 1 => some ⟨2,.L,some 5⟩
  | 1, 2 => some ⟨4,.R,some 1⟩
  | 1, 3 => some ⟨3,.L,some 5⟩
  | 1, 4 => some ⟨1,.R,some 1⟩
  | 2, 0 => some ⟨3,.L,some 3⟩
  | 2, 1 => some ⟨4,.L,some 3⟩
  | 2, 2 => some ⟨4,.R,some 2⟩
  | 2, 3 => some ⟨3,.L,some 3⟩
  | 2, 4 => some ⟨1,.R,some 2⟩
  | 3, 0 => some ⟨1,.R,some 4⟩
  | 3, 1 => some ⟨4,.L,some 3⟩
  | 3, 2 => some ⟨4,.L,some 3⟩
  | 3, 3 => some ⟨3,.R,some 1⟩
  | 3, 4 => some ⟨2,.L,some 3⟩
  | 4, 0 => some ⟨0,.R,some 5⟩
  | 4, 1 => some ⟨0,.L,some 0⟩
  | 4, 2 => some ⟨3,.R,some 1⟩
  | 4, 3 => some ⟨1,.L,some 4⟩
  | 4, 4 => some ⟨0,.R,some 2⟩
  | 5, 0 => some ⟨4,.R,some 0⟩
  | 5, 1 => some ⟨4,.L,some 5⟩
  | 5, 2 => some ⟨4,.L,some 0⟩
  | 5, 3 => some ⟨3,.R,some 4⟩
  | 5, 4 => some ⟨2,.L,some 5⟩
  | _,_ => none
def labels : Label := ⟨1,0,2,3,4⟩
def aux := 5
def word : W := [true,false,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false]
def enter := Mix.frame labels (ink 2) [4] word 1
theorem core : Core machine labels aux 2 := by constructor <;> rfl
def defined := total ((List.range 6).map fun i =>
  total ((List.range 5).map fun x => if (machine i x).isSome then 1 else 0))
def work := total ((List.range 6).map fun i =>
  total ((List.range 5).map fun x => if ((machine i x).bind Action.next).isSome then 1 else 0))
theorem starts : One.Starts word := ⟨_,rfl⟩
theorem valid : ValidTM 6 5 machine := by
  have small : ∀ i,i<6 → i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by intros; omega
  constructor
  · intro q x hq hx
    have a : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
    rcases small q hq with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases a with rfl|rfl|rfl|rfl|rfl <;> simp [machine]
  · intro q x h
    by_cases p : q<6
    · obtain ⟨a,rfl⟩ : ∃ a,x=a+5 := ⟨x-5,by omega⟩
      rcases small q p with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · obtain ⟨a,rfl⟩ : ∃ a,q=a+6 := ⟨q-6,by omega⟩
      rfl
theorem budget : ValidTM 6 5 machine ∧ defined=30 ∧ work=29 := ⟨valid,rfl,rfl⟩
structure Segment (a b : Config) (n : Nat) : Prop where
  run : Reaches machine a b n
theorem join {a b c m n} (u : Segment a b m) (v : Segment b c n) :
    Segment a c (m+n) := ⟨reaches_trans u.run v.run⟩
set_option maxRecDepth 10000
def cfg56 := R 3 [1, 2, 4] [0, 4, 1, 1, 1, 1]
theorem step56 : Segment initConfig cfg56 56 := ⟨by rfl⟩
def cfg112 := R 1 [1, 1, 3, 1] [4, 4, 4, 4, 4, 2, 4, 2, 3]
theorem step112 : Segment cfg56 cfg112 56 := ⟨by rfl⟩
theorem to112 : Segment initConfig cfg112 112 := join step56 step112
def cfg168 := R 3 [1, 1, 0, 1, 3, 1] [1, 4, 4, 2, 4, 2, 3]
theorem step168 : Segment cfg112 cfg168 56 := ⟨by rfl⟩
theorem to168 : Segment initConfig cfg168 168 := join to112 step168
def cfg224 := R 3 [4, 1, 0, 1, 1, 1, 1, 1, 3, 1] [1, 2, 3]
theorem step224 : Segment cfg168 cfg224 56 := ⟨by rfl⟩
theorem to224 : Segment initConfig cfg224 224 := join to168 step224
def cfg280 := R 1 [1, 1, 1, 1, 1, 1, 3, 1] [4, 2, 2, 4, 1]
theorem step280 : Segment cfg224 cfg280 56 := ⟨by rfl⟩
theorem to280 : Segment initConfig cfg280 280 := join to224 step280
def cfg336 := R 3 [1, 1, 0, 1, 3, 1] [1, 4, 4, 2, 2, 4, 2, 3]
theorem step336 : Segment cfg280 cfg336 56 := ⟨by rfl⟩
theorem to336 : Segment initConfig cfg336 336 := join to280 step336
def cfg392 := R 2 [0, 1, 1, 1, 1, 1, 3, 1] [4, 2, 2, 4, 2, 3]
theorem step392 : Segment cfg336 cfg392 56 := ⟨by rfl⟩
theorem to392 : Segment initConfig cfg392 392 := join to336 step392
def cfg448 := R 1 [2, 1, 1, 1, 1, 1, 3, 1] [4, 2, 1, 0, 1, 1]
theorem step448 : Segment cfg392 cfg448 56 := ⟨by rfl⟩
theorem to448 : Segment initConfig cfg448 448 := join to392 step448
def cfg504 := R 2 [4, 1, 1, 1, 1, 1, 1, 0, 3, 1] [2, 2, 4, 2]
theorem step504 : Segment cfg448 cfg504 56 := ⟨by rfl⟩
theorem to504 : Segment initConfig cfg504 504 := join to448 step504
def cfg560 := R 3 [1, 1, 1, 0, 1, 1, 3, 1] [1, 2, 2, 2, 4, 2, 3]
theorem step560 : Segment cfg504 cfg560 56 := ⟨by rfl⟩
theorem to560 : Segment initConfig cfg560 560 := join to504 step560
def cfg616 := R 4 [1, 1, 1, 1, 1, 1, 3, 1] [4, 2, 2, 2, 4, 2, 3]
theorem step616 : Segment cfg560 cfg616 56 := ⟨by rfl⟩
theorem to616 : Segment initConfig cfg616 616 := join to560 step616
def cfg672 := R 5 [1, 1, 1, 1, 1, 1, 3, 1] [2, 2, 1, 1, 0, 1, 1]
theorem step672 : Segment cfg616 cfg672 56 := ⟨by rfl⟩
theorem to672 : Segment initConfig cfg672 672 := join to616 step672
def cfg728 := R 5 [4, 1, 1, 1, 1, 1, 1, 1, 3, 1] [4, 2, 2, 4, 2]
theorem step728 : Segment cfg672 cfg728 56 := ⟨by rfl⟩
theorem to728 : Segment initConfig cfg728 728 := join to672 step728
def cfg784 := R 3 [1, 1, 1, 1, 0, 1, 3, 1] [1, 2, 2, 2, 2, 4, 2, 3]
theorem step784 : Segment cfg728 cfg784 56 := ⟨by rfl⟩
theorem to784 : Segment initConfig cfg784 784 := join to728 step784
def cfg840 := R 2 [4, 4, 4, 1, 1, 0, 1, 1, 1, 1, 3, 1] [2, 4, 2, 3]
theorem step840 : Segment cfg784 cfg840 56 := ⟨by rfl⟩
theorem to840 : Segment initConfig cfg840 840 := join to784 step840
def cfg896 := R 5 [3, 1, 1, 1, 1, 1, 1, 1, 3, 1] [4, 2, 2, 4, 2, 3]
theorem step896 : Segment cfg840 cfg896 56 := ⟨by rfl⟩
theorem to896 : Segment initConfig cfg896 896 := join to840 step896
def cfg952 := R 1 [1, 2, 1, 1, 1, 1, 3, 1] [4, 2, 2, 1, 1, 0, 1, 1]
theorem step952 : Segment cfg896 cfg952 56 := ⟨by rfl⟩
theorem to952 : Segment initConfig cfg952 952 := join to896 step952
def cfg1008 := R 1 [4, 1, 1, 1, 1, 1, 1, 1, 3, 1] [2, 2, 2, 2, 4, 1]
theorem step1008 : Segment cfg952 cfg1008 56 := ⟨by rfl⟩
theorem to1008 : Segment initConfig cfg1008 1008 := join to952 step1008
def cfg1064 := R 2 [4, 1, 1, 1, 1, 1, 0, 1, 3, 1] [2, 2, 2, 2, 4, 2, 3]
theorem step1064 : Segment cfg1008 cfg1064 56 := ⟨by rfl⟩
theorem to1064 : Segment initConfig cfg1064 1064 := join to1008 step1064
def cfg1120 := R 2 [4, 1, 4, 4, 4, 4, 4, 1, 1, 1, 0, 1, 1, 1, 3, 1] [3]
theorem step1120 : Segment cfg1064 cfg1120 56 := ⟨by rfl⟩
theorem to1120 : Segment initConfig cfg1120 1120 := join to1064 step1120
def cfg1176 := R 2 [4, 4, 4, 0, 1, 1, 1, 1, 1, 1, 3, 1] [2, 2, 4, 2, 3]
theorem step1176 : Segment cfg1120 cfg1176 56 := ⟨by rfl⟩
theorem to1176 : Segment initConfig cfg1176 1176 := join to1120 step1176
def cfg1232 := R 1 [4, 1, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 3, 1] [3]
theorem step1232 : Segment cfg1176 cfg1232 56 := ⟨by rfl⟩
theorem to1232 : Segment initConfig cfg1232 1232 := join to1176 step1232
def cfg1288 := R 1 [4, 4, 4, 1, 1, 1, 2, 1, 1, 1, 3, 1] [1, 1, 0, 1, 1]
theorem step1288 : Segment cfg1232 cfg1288 56 := ⟨by rfl⟩
theorem to1288 : Segment initConfig cfg1288 1288 := join to1232 step1288
def cfg1344 := R 1 [1, 1, 3, 1] [4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 4, 1]
theorem step1344 : Segment cfg1288 cfg1344 56 := ⟨by rfl⟩
theorem to1344 : Segment initConfig cfg1344 1344 := join to1288 step1344
def cfg1400 := R 3 [1, 0, 3, 1] [1, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 4, 2, 3]
theorem step1400 : Segment cfg1344 cfg1400 56 := ⟨by rfl⟩
theorem to1400 : Segment initConfig cfg1400 1400 := join to1344 step1400
def cfg1456 := R 3 [1, 0, 1, 1, 3, 1] [1, 4, 4, 2, 2, 2, 2, 2, 2, 4, 2, 3]
theorem step1456 : Segment cfg1400 cfg1456 56 := ⟨by rfl⟩
theorem to1456 : Segment initConfig cfg1456 1456 := join to1400 step1456
def cfg1512 := R 2 [4, 4, 4, 1, 0, 1, 1, 1, 1, 1, 3, 1] [2, 2, 2, 4, 2, 3]
theorem step1512 : Segment cfg1456 cfg1512 56 := ⟨by rfl⟩
theorem to1512 : Segment initConfig cfg1512 1512 := join to1456 step1512
def cfg1568 := R 1 [4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 3, 1] [2, 4, 2, 3]
theorem step1568 : Segment cfg1512 cfg1568 56 := ⟨by rfl⟩
theorem to1568 : Segment initConfig cfg1568 1568 := join to1512 step1568
def cfg1624 := R 4 [1, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 3, 1] [2, 3]
theorem step1624 : Segment cfg1568 cfg1624 56 := ⟨by rfl⟩
theorem to1624 : Segment initConfig cfg1624 1624 := join to1568 step1624
def cfg1680 := R 1 [4, 4, 4, 1, 1, 1, 1, 2, 1, 1, 3, 1] [2, 1, 1, 0, 1, 1]
theorem step1680 : Segment cfg1624 cfg1680 56 := ⟨by rfl⟩
theorem to1680 : Segment initConfig cfg1680 1680 := join to1624 step1680
def cfg1736 := R 3 [1, 1, 1, 1, 1, 2, 3, 1] [1, 2, 2, 2, 2, 2, 2, 2, 4, 1]
theorem step1736 : Segment cfg1680 cfg1736 56 := ⟨by rfl⟩
theorem to1736 : Segment initConfig cfg1736 1736 := join to1680 step1736
def cfg1792 := R 2 [4, 1, 4, 4, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 0, 3, 1] []
theorem step1792 : Segment cfg1736 cfg1792 56 := ⟨by rfl⟩
theorem to1792 : Segment initConfig cfg1792 1792 := join to1736 step1792
def cfg1848 := R 2 [4, 4, 4, 1, 1, 1, 1, 0, 1, 1, 3, 1] [2, 2, 2, 2, 4, 2, 3]
theorem step1848 : Segment cfg1792 cfg1848 56 := ⟨by rfl⟩
theorem to1848 : Segment initConfig cfg1848 1848 := join to1792 step1848
def cfg1904 := R 2 [4, 4, 4, 4, 4, 1, 1, 0, 1, 1, 1, 1, 3, 1] [2, 2, 4, 2, 3]
theorem step1904 : Segment cfg1848 cfg1904 56 := ⟨by rfl⟩
theorem to1904 : Segment initConfig cfg1904 1904 := join to1848 step1904
def cfg1960 := R 3 [4, 4, 4, 0, 1, 1, 1, 1, 1, 1, 3, 1] [4, 2, 2, 2, 4, 2, 3]
theorem step1960 : Segment cfg1904 cfg1960 56 := ⟨by rfl⟩
theorem to1960 : Segment initConfig cfg1960 1960 := join to1904 step1960
def cfg2016 := R 4 [3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 3, 1] [2, 2, 2, 2, 4, 2, 3]
theorem step2016 : Segment cfg1960 cfg2016 56 := ⟨by rfl⟩
theorem to2016 : Segment initConfig cfg2016 2016 := join to1960 step2016
def cfg2072 := R 0 [3, 1, 1, 1, 1, 1, 1, 1, 3, 1] [3, 1, 1, 1, 1, 1, 0, 1, 1]
theorem step2072 : Segment cfg2016 cfg2072 56 := ⟨by rfl⟩
theorem to2072 : Segment initConfig cfg2072 2072 := join to2016 step2072
def cfg2128 := R 5 [1, 1, 3, 1] [2, 4, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 0, 1, 1]
theorem step2128 : Segment cfg2072 cfg2128 56 := ⟨by rfl⟩
theorem to2128 : Segment initConfig cfg2128 2128 := join to2072 step2128
def cfg2184 := R 5 [] [0, 2, 4, 2, 4, 4, 4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 0, 1, 1]
theorem step2184 : Segment cfg2128 cfg2184 56 := ⟨by rfl⟩
theorem to2184 : Segment initConfig cfg2184 2184 := join to2128 step2184
def cfg2240 := R 5 [4, 1, 1, 1, 1, 1, 1, 1, 3, 1, 2, 4] [4, 2, 2, 2, 2, 2, 3, 1, 1]
theorem step2240 : Segment cfg2184 cfg2240 56 := ⟨by rfl⟩
theorem to2240 : Segment initConfig cfg2240 2240 := join to2184 step2240
def cfg2296 := R 3 [4, 4, 4, 1, 1, 1, 1, 1, 0, 1, 3, 1, 2, 4] [4, 2, 2, 2, 3, 1, 1]
theorem step2296 : Segment cfg2240 cfg2296 56 := ⟨by rfl⟩
theorem to2296 : Segment initConfig cfg2296 2296 := join to2240 step2296
def cfg2352 := R 3 [0, 1, 1, 1, 3, 1, 2, 4] [1, 4, 4, 2, 2, 2, 2, 2, 2, 2, 3, 1, 1]
theorem step2352 : Segment cfg2296 cfg2352 56 := ⟨by rfl⟩
theorem to2352 : Segment initConfig cfg2352 2352 := join to2296 step2352
def cfg2408 := R 3 [4, 0, 1, 1, 1, 1, 1, 1, 3, 1, 2, 4] [4, 2, 2, 2, 2, 2, 3, 1, 1]
theorem step2408 : Segment cfg2352 cfg2408 56 := ⟨by rfl⟩
theorem to2408 : Segment initConfig cfg2408 2408 := join to2352 step2408
def cfg2464 := R 5 [3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 3, 1, 2, 4] [4, 2, 3, 1, 1]
theorem step2464 : Segment cfg2408 cfg2464 56 := ⟨by rfl⟩
theorem to2464 : Segment initConfig cfg2464 2464 := join to2408 step2464
theorem step2474 : Segment cfg2464 enter 10 := ⟨by rfl⟩
theorem to2474 : Segment initConfig enter 2474 := join to2464 step2474
theorem boot : Reaches machine initConfig enter 2474 := to2474.run

end BB.Cut.Split.N65B
