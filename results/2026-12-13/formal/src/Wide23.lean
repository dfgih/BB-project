import ThirdWindows
namespace BB.Seventeen.Three.W23
open Pairs (Run east west)
private theorem six (x : Nat) (hx : x<6) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 := by omega
private theorem five (x : Nat) (hx : x<5) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega

/- 3RB1LB3LA2RA4LA2RD_3RD3RB1LA2RC3LE5RB_3LA3LB---2RC4LB---_5RC3RD---4LA3LE---_5RB---5LE1LE------ -/
def machine : TM
  | 0, 0 => some ⟨3,Dir.R,some 1⟩
  | 0, 1 => some ⟨1,Dir.L,some 1⟩
  | 0, 2 => some ⟨3,Dir.L,some 0⟩
  | 0, 3 => some ⟨2,Dir.R,some 0⟩
  | 0, 4 => some ⟨4,Dir.L,some 0⟩
  | 0, 5 => some ⟨2,Dir.R,some 3⟩
  | 1, 0 => some ⟨3,Dir.R,some 3⟩
  | 1, 1 => some ⟨3,Dir.R,some 1⟩
  | 1, 2 => some ⟨1,Dir.L,some 0⟩
  | 1, 3 => some ⟨2,Dir.R,some 2⟩
  | 1, 4 => some ⟨3,Dir.L,some 4⟩
  | 1, 5 => some ⟨5,Dir.R,some 1⟩
  | 2, 0 => some ⟨3,Dir.L,some 0⟩
  | 2, 1 => some ⟨3,Dir.L,some 1⟩
  | 2, 3 => some ⟨2,Dir.R,some 2⟩
  | 2, 4 => some ⟨4,Dir.L,some 1⟩
  | 3, 0 => some ⟨5,Dir.R,some 2⟩
  | 3, 1 => some ⟨3,Dir.R,some 3⟩
  | 3, 3 => some ⟨4,Dir.L,some 0⟩
  | 3, 4 => some ⟨3,Dir.L,some 4⟩
  | 4, 0 => some ⟨5,Dir.R,some 1⟩
  | 4, 2 => some ⟨5,Dir.L,some 4⟩
  | 4, 3 => some ⟨1,Dir.L,some 4⟩
  | _,_ => none
theorem budget : Budget machine 5 23 := by
  apply certify _ _ rfl
  · intro q x hq hx
    rcases five q hq with rfl|rfl|rfl|rfl|rfl <;>
      rcases six x hx with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro q x h
    by_cases hq : q<5
    · obtain ⟨z,rfl⟩ : ∃ z,x=z+6 := ⟨x-6,by omega⟩
      rcases five q hq with rfl|rfl|rfl|rfl|rfl <;> rfl
    · obtain ⟨z,rfl⟩ : ∃ z,q=z+5 := ⟨q-5,by omega⟩
      rfl

def name : Nat → Nat
  | 0 => 2
  | 2 => 0
  | s => s
def old : Nat → Nat
  | 0 => 2
  | 2 => 0
  | s => s
theorem inverse (q : Nat) : name (old q)=q := by
  rcases Nat.lt_or_ge q 5 with h|h
  · rcases Pairs.Instr.small5 q h with rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨x,rfl⟩ : ∃ x,q=x+5 := ⟨q-5,by omega⟩
  rfl

def paint (c : Config) := {c with st:=c.st.map name}
def logic : TM := fun q x =>
  (machine (name q) x).map fun a => {a with next:=a.next.map old}
theorem rich : Rich logic := by
  constructor
  · constructor <;> rfl
  all_goals rfl

theorem action (q x : Nat) :
    (logic q x).map (fun a => {a with next:=a.next.map name}) = machine (name q) x := by
  unfold logic
  cases machine (name q) x with
  | none => rfl
  | some a =>
    cases a with
    | mk w d p =>
      cases p <;> simp [inverse]

theorem onestep (c : Config) : (step logic c).map paint=step machine (paint c) := by
  cases c with
  | mk q l x r =>
    cases q with
    | none => rfl
    | some q =>
      simp only [step,paint,show (some q).map name = some (name q) from rfl,←action]
      cases logic q x with
      | none => rfl
      | some a =>
        cases a with
        | mk w d p =>
          cases d <;> cases l <;> cases r <;> rfl

theorem lift (c : Config) (n : Nat) : (steps logic n c).map paint=steps machine n (paint c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [steps,steps,←onestep]
    cases step logic c with
    | none => rfl
    | some d => exact ih d

theorem transport {c d : Config} (a : Run logic c d) : Run machine (paint c) (paint d) := by
  obtain ⟨n,r⟩ := a
  refine ⟨n,?_⟩
  unfold Reaches at *
  rw [←lift,r]
  rfl

theorem boot : Reaches machine initConfig (paint (X 0 2 0 [4])) 23 := by rfl

theorem first : Run logic (X 0 2 0 [4]) (X 1 35 1 [4]) := by
  have a := ascend rich.toCore 2 0 []
  rw [show fall P 2 0+1=15 from rfl] at a
  have b : Reaches logic (X 1 0 15 []) (L A (rep 30 3 [5]) (rep 6 3 [4])) 27 := by rfl
  have c := mirror rich.toCore 30 6 [5] []
  rw [show 6+30=35+1 by decide] at c
  exact ((a.trans ⟨_,b⟩).trans c).trans (high rich.toCore _ _)

theorem reflect (m : Nat) :
    Reaches logic (X2 0 m []) (L A (rep (2*m+1) 3 [5,5]) (rep 6 3 [4])) 27 := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [show 2*(m+1)=2*m+2 by omega]
    unfold X2 stk
    rw [show 2*(m+1)=2*m+2 by omega]
    rfl

def out (m : Nat) := fall Z (2*m+6) 1

theorem go (m : Nat) : Run logic (X2 0 m []) (goal (out m) []) := by
  have b := mirror rich.toCore (2*m+1) 6 [5,5] []
  rw [show 6+(2*m+1)=2*m+6+1 by omega] at b
  have a : Run logic (X2 0 m []) _ := ⟨_,reflect m⟩
  exact ((a.trans b).trans (reset rich _ _)).trans (complete rich _ _ _)

theorem run (k : Nat) : Run logic (X 1 k 1 [4]) (goal (out (fall Y k 1)) []) :=
  (stepUp rich k 1 []).trans (go _)

theorem unpaint (v : Nat) : paint (goal v [])=goal v [] := rfl
theorem accepted : Budget machine 5 23 ∧ Result machine (out (fall Y 35 1)) := by
  have a := transport (first.trans (run 35))
  rw [unpaint] at a
  exact ⟨budget,conclude boot a rfl⟩

end BB.Seventeen.Three.W23
