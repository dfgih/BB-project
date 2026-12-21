import EighteenEnd

namespace BB.Re64Q
open Eighteen (X Y fall Core finish start cold endD R L B E)
open Pairs.Instr (total)
open Compressed66 (score count countRep blankScoreLeTime)
/- 1LD3LE1RZ1RA_2LF0RA1RB3LF_0LF2LC1RC1RD_1RD2RA3LC3RA_3RF2LE0LE3LE_2RF0LC1RB2LE -/
def machine : TM
  | 0, 0 => some ⟨1,Dir.L,some 3⟩
  | 0, 1 => some ⟨3,Dir.L,some 4⟩
  | 0, 2 => some ⟨1,Dir.R,none⟩
  | 0, 3 => some ⟨1,Dir.R,some 0⟩
  | 1, 0 => some ⟨2,Dir.L,some 5⟩
  | 1, 1 => some ⟨0,Dir.R,some 0⟩
  | 1, 2 => some ⟨1,Dir.R,some 1⟩
  | 1, 3 => some ⟨3,Dir.L,some 5⟩
  | 2, 0 => some ⟨0,Dir.L,some 5⟩
  | 2, 1 => some ⟨2,Dir.L,some 2⟩
  | 2, 2 => some ⟨1,Dir.R,some 2⟩
  | 2, 3 => some ⟨1,Dir.R,some 3⟩
  | 3, 0 => some ⟨1,Dir.R,some 3⟩
  | 3, 1 => some ⟨2,Dir.R,some 0⟩
  | 3, 2 => some ⟨3,Dir.L,some 2⟩
  | 3, 3 => some ⟨3,Dir.R,some 0⟩
  | 4, 0 => some ⟨3,Dir.R,some 5⟩
  | 4, 1 => some ⟨2,Dir.L,some 4⟩
  | 4, 2 => some ⟨0,Dir.L,some 4⟩
  | 4, 3 => some ⟨3,Dir.L,some 4⟩
  | 5, 0 => some ⟨2,Dir.R,some 5⟩
  | 5, 1 => some ⟨0,Dir.L,some 2⟩
  | 5, 2 => some ⟨1,Dir.R,some 1⟩
  | 5, 3 => some ⟨2,Dir.L,some 4⟩
  | _, _ => none

def work := total ((List.range 6).map fun q =>
  total ((List.range 4).map fun x =>
    match machine q x with
    | some ⟨_,_,some _⟩ => 1
    | _ => 0))

theorem valid : ValidTM 6 4 machine := by
  have six (x : Nat) (h : x<6) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 := by omega
  constructor
  · intro q x hq hx
    have four : x=0 ∨ x=1 ∨ x=2 ∨ x=3 := by omega
    rcases six q hq with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases four with rfl|rfl|rfl|rfl <;> simp [machine]
  · intro q x h
    by_cases hq : q<6
    · obtain ⟨z,rfl⟩ : ∃ z,x=z+4 := ⟨x-4,by omega⟩
      rcases six q hq with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · obtain ⟨z,rfl⟩ : ∃ z,q=z+6 := ⟨q-6,by omega⟩
      rfl

theorem core : Core machine := by constructor <;> rfl
def mid := X 1 0 5 (rep 11 2 [3,1])
set_option maxRecDepth 16000 in
theorem boot : Reaches machine initConfig cold 147 := by rfl
theorem up : Reaches machine cold mid 27 := by rfl
theorem coast : Reaches machine mid start 11 := by rfl
theorem loaded : Reaches machine initConfig start 185 :=
  reaches_trans boot (reaches_trans up coast)

def lead (k : Nat) (u : List Nat) := R 3 (rep (k+1) 1 []) (3::u)
def gate (k : Nat) (u : List Nat) := R E (rep (k+1) 1 []) (3::u)
theorem pre1 (k : Nat) : Reaches machine (lead k [1]) (gate k [3]) 2 := by rfl
theorem pre3 (k : Nat) : Reaches machine (lead k [3]) (gate k [0,3]) 6 := by rfl
theorem pre03 (k : Nat) : Reaches machine (lead k [0,3]) (gate k [3,3]) 4 := by rfl
theorem pre33 (k : Nat) : Reaches machine (lead k [3,3]) (gate k [2,0,3]) 8 := by rfl

def sweep (k j : Nat) (u : List Nat) := L E (rep k 1 []) (rep j 2 (3::u))
def ready (k j : Nat) (u : List Nat) := R B (rep (j+1) 1 [3]) (rep k 2 (3::u))
theorem first (k : Nat) (u) : Reaches machine (gate k u) (sweep (k+1) 0 u) 1 := by rfl
theorem left (k j : Nat) (u) : Reaches machine (sweep (k+1) j u) (sweep k (j+1) u) 1 := by
  cases k <;> rfl
theorem back (k j : Nat) (u) : Reaches machine (sweep k j u) (sweep 0 (k+j) u) k := by
  induction k generalizing j with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [show (k+1)+j=k+(j+1) by omega]
    have a := reaches_trans (left k j u) (ih (j+1))
    rw [Nat.add_comm 1 k] at a
    exact a
theorem turn (k : Nat) (u) : Reaches machine (sweep 0 (k+1) u) (ready k 0 u) 2 := by
  cases k <;> rfl
theorem right (k j : Nat) (u) : Reaches machine (ready (k+1) j u) (ready k (j+1) u) 1 := by
  cases k <;> rfl
theorem forth (k j : Nat) (u) : Reaches machine (ready k j u) (ready 0 (k+j) u) k := by
  induction k generalizing j with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih =>
    rw [show (k+1)+j=k+(j+1) by omega]
    have a := reaches_trans (right k j u) (ih (j+1))
    rw [Nat.add_comm 1 k] at a
    exact a

theorem reload (k : Nat) (u) : Reaches machine (gate k u) (X 1 k 0 (3::u)) (2*(k+1)+2) := by
  rw [show 2*(k+1)+2=1+(k+1)+(2+k) by omega]
  exact reaches_trans (reaches_trans (first k u) (back (k+1) 0 u)) (reaches_trans (turn k u) (forth k 0 u))

def done (v : Nat) : Config := ⟨none,1::3::rep (v+2) 1 [],0,[3]⟩
theorem close (v : Nat) : Reaches machine (endD v [2,0,3]) (done v) 2 := by rfl
theorem points (v : Nat) : score (done v)=v+5 := by
  simp [score,done,count,countRep (s:=1) (by decide)]
  <;> omega

end BB.Re64Q
