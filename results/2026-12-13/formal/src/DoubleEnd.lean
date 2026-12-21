import DoubleRows
namespace BB.Double
open Pairs (Run east west forward backward stay)
open Pairs.Instr (total Stops stopOfRun)
open Compressed66 (score count countRep)
open TwentyTwo (P Y fall seed)
open TwentyTwo.Third (Z)
def Budget (tm : TM) (s n : Nat) :=
  ValidTM s 6 tm ∧
  total ((List.range s).map fun q => total ((List.range 6).map fun x => if (tm q x).isSome then 1 else 0))=n ∧
  ∀ q x a, tm q x=some a → a.next≠none

def checked (s : Nat) (a : Option Action) : Bool :=
  match a with
  | none => true
  | some d => match d.next with
    | none => false
    | some q => decide (d.write<6 ∧ q<s)

theorem certify {s n : Nat} {tm : TM}
    (inside : ∀ q x,q<s → x<6 → checked s (tm q x)=true)
    (outside : ∀ q x,s≤q ∨ 6≤x → tm q x=none)
    (slots : total ((List.range s).map fun q => total ((List.range 6).map fun x => if (tm q x).isSome then 1 else 0))=n) :
    Budget tm s n := by
  refine ⟨⟨?_,outside⟩,slots,?_⟩
  · intro q x p r
    have h := inside q x p r
    cases e : tm q x with
    | none => trivial
    | some d =>
      rw [e] at h
      cases f : d.next <;> simp [checked,f] at h ⊢
      exact h
  · intro q x a e
    by_cases p : s≤q ∨ 6≤x
    · rw [outside q x p] at e;contradiction
    have h := inside q x (by omega) (by omega)
    rw [e] at h
    intro f
    simp [checked,f] at h

/- 4LC------5LB4LB1RA_---3LC------------_2RE5LC1RD1RC5LF4LC_---------3LB1RA1RD_3RE---3LE2RE5LE1RA_0LE3LF------------ -/
def machine : TM
  | 0, 0 => some ⟨4,Dir.L,some 2⟩
  | 0, 3 => some ⟨5,Dir.L,some 1⟩
  | 0, 4 => some ⟨4,Dir.L,some 1⟩
  | 0, 5 => some ⟨1,Dir.R,some 0⟩
  | 1, 1 => some ⟨3,Dir.L,some 2⟩
  | 2, 0 => some ⟨2,Dir.R,some 4⟩
  | 2, 1 => some ⟨5,Dir.L,some 2⟩
  | 2, 2 => some ⟨1,Dir.R,some 3⟩
  | 2, 3 => some ⟨1,Dir.R,some 2⟩
  | 2, 4 => some ⟨5,Dir.L,some 5⟩
  | 2, 5 => some ⟨4,Dir.L,some 2⟩
  | 3, 3 => some ⟨3,Dir.L,some 1⟩
  | 3, 4 => some ⟨1,Dir.R,some 0⟩
  | 3, 5 => some ⟨1,Dir.R,some 3⟩
  | 4, 0 => some ⟨3,Dir.R,some 4⟩
  | 4, 2 => some ⟨3,Dir.L,some 4⟩
  | 4, 3 => some ⟨2,Dir.R,some 4⟩
  | 4, 4 => some ⟨5,Dir.L,some 4⟩
  | 4, 5 => some ⟨1,Dir.R,some 0⟩
  | 5, 0 => some ⟨0,Dir.L,some 4⟩
  | 5, 1 => some ⟨3,Dir.L,some 5⟩
  | _, _ => none
theorem budget : Budget machine 6 21 := by
  have six (x : Nat) (h : x<6) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 := by omega
  apply certify _ _ rfl
  · intro q x hq hx
    have four : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 := by omega
    rcases six q hq with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases four with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro q x h
    by_cases hq : q<6
    · obtain ⟨z,rfl⟩ : ∃ z,x=z+6 := ⟨x-6,by omega⟩
      rcases six q hq with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · obtain ⟨z,rfl⟩ : ∃ z,q=z+6 := ⟨q-6,by omega⟩
      rfl

theorem core : Core machine := by constructor <;> rfl

def start := X 1 2 3 [4]
def outcome (k m : Nat) := fall Z (2*(fall Y k m+2)) 5
def Vout := outcome 2 3
theorem loaded : Reaches machine initConfig start 40 := by rfl

theorem empty {tm : TM} (h : Core tm) (k : Nat) :
    Run tm (X 2 k 0 []) (X 2 k 5 [4]) := by
  have a := (west h.A0 (rep (k+1) 1 [3,3]) []).trans (backward h.C1 (k+1) [3,3] [4])
  exact a.trans (high2 h k [4])

theorem addTwo {tm : TM} (h : Core tm) (k m : Nat) :
    Run tm (X 2 k (m+1) []) (X 2 (k+2) m []) := by
  let l := stack 2 m
  have a := (west h.A0 (rep (k+1) 1 (2::l)) []).trans (backward h.C1 (k+1) (2::l) [4])
  have b := (east h.C2 l (rep (k+1) 5 [4])).trans (forward h.D5 (k+1) (1::l) [4])
  rw [rep_snoc_one] at b
  exact (a.trans b).trans (east h.D4 _ [])

theorem allTwo {tm : TM} (h : Core tm) (k m : Nat) :
    Run tm (X 2 k m []) (X 2 (k+2*m) 5 [4]) := by
  induction m generalizing k with
  | zero => exact empty h _
  | succ m ih =>
    rw [show k+2*(m+1)=k+2+2*m by omega]
    exact (addTwo h k m).trans (ih _)

theorem endStage {tm : TM} (h : Core tm) (m : Nat) :
    Run tm (X 2 0 m []) (endF (fall Z (2*m) 5) []) := by
  have a := allTwo h 0 m
  rw [Nat.zero_add] at a
  exact a.trans (last h _ _ [])

theorem endFrom (k m : Nat) :
    Run machine (X 1 k m [4]) (endF (outcome k m) []) :=
  (rise core k m []).trans (endStage core (fall Y k m + 2))

theorem full : Run machine start (endF Vout []) := endFrom 2 3

theorem points (m : Nat) : score (endF m [])=m+4 := by
  change 0+1+count (rep (m+2) 3 [5])=m+4
  rw [countRep (s:=3) (by decide)]
  simp [count]
  omega

theorem final {m : Nat} (h : Pairs.Run machine start (endF m [])) :
    ∃ t, Stops machine (40+t) (endF m []) ∧ score (endF m [])=m+4 ∧ m+4≤40+t := by
  obtain ⟨t,r⟩ := h
  have z := stopOfRun (reaches_trans loaded r) (by exact nofun) rfl
  exact ⟨t,z.1,points m,Nat.le_trans (Nat.le_of_eq (points m).symm) z.2⟩

theorem accepted : Budget machine 6 21 ∧ Reaches machine initConfig start 40 ∧
    ∃ t, Stops machine (40+t) (endF Vout []) ∧ score (endF Vout [])=Vout+4 ∧ Vout+4≤40+t :=
  ⟨budget,loaded,final full⟩

end BB.Double
#print axioms BB.Double.accepted
