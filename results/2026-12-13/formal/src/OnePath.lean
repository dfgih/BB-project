import OneRound
namespace BB.Cut.One
open Pairs (Run)
open Pairs.Instr (Stops stopOfRun paid)
open Compressed66 (count countRep score)
def Starts (v : W) := ∃ r, v=true::r

theorem nilPath {v k z} (r : Path v k z) (e : v=[]) : k=z := by
  cases r with
  | terminal => rfl
  | step a _ => cases a <;> simp at e

theorem lastOrMore {tm q} (h : Core tm q) {v w i j} (a : Next v i w j) (g : Starts v) :
    (w=[] ∧ j=i+1 ∧ Run tm (frame q v i) (terminal q i)) ∨
    (Starts w ∧ Run tm (frame q v i) (frame q w j)) := by
  unfold frame
  obtain ⟨t,b⟩ := g
  cases a with
  | close v k =>
    right
    constructor
    · cases w with
      | nil => cases b
      | cons x v => cases b; exact ⟨_,rfl⟩
    rw [push_app]
    exact ll h.H3 _ (rep (i+1) 1 [])
  | root p k =>
    rw [push_app]
    by_cases e : Dyck.enc p=[]
    · rw [e];exact .inl ⟨rfl,rfl,single h 0 i⟩
    exact .inr ⟨firstOpen e,balanced h p e 0 i⟩
  | @child u n p k w c =>
    obtain ⟨x,z,r⟩ := positive h u n p 0 i
    right
    constructor
    · cases u with
      | nil => cases b
      | cons x u => cases b; exact ⟨_,rfl⟩
    rw [push_app,sameCopy c z]
    exact r

theorem runPath {tm q} (h : Core tm q) {v k z} (r : Path v k z) (g : Starts v) :
    ∃ j,z=j+1 ∧ Run tm (frame q v k) (terminal q j) := by
  induction r with
  | terminal => obtain ⟨t,d⟩ := g;cases d
  | step a b ih =>
    rcases lastOrMore h a g with ⟨e,p,s⟩|⟨f,t⟩
    · exact ⟨_,(nilPath b e).symm.trans p,s⟩
    obtain ⟨j,e,r⟩ := ih f
    exact ⟨_,e,t.trans r⟩

theorem points (q : Label) (j : Nat) : score (terminal q j) = j+2 := by
  change 1+0+count (rep (j+1) 1 [])=_
  rw [countRep (s:=1) (by decide)]
  simp [count];omega

theorem conditional {tm q} (h : Core tm q) {v k z n}
    (boot : Reaches tm initConfig (frame q v k) n) (g : Starts v)
    (stop : tm q.H 0 = none) (p : Path v k z) :
    ∃ j t,z=j+1 ∧ Stops tm (n+t) (terminal q j) ∧ score (terminal q j)=z+1 ∧ z+1≤n+t := by
  obtain ⟨j,rfl,t,r⟩ := runPath h p g
  have a : paid tm (terminal q j)=none := by
    change (Option.bind (tm q.H 0) fun _ => step tm (terminal q j))=none
    rw [stop];rfl
  obtain ⟨b,c⟩ := stopOfRun (reaches_trans boot r) (by exact nofun) a
  exact ⟨j,t,rfl,b,points q j,Nat.le_trans (Nat.le_of_eq (points q j).symm) c⟩

end BB.Cut.One
