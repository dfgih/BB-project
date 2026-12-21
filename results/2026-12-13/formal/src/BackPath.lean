import BackRound
namespace BB.Cut.Back
open Shift (Core Dye rrN lrN grow0N west buf)
open Pairs (Run)
open Pairs.Instr (Stops stopOfRun paid)
open Compressed66 (count countRep score)
open One (Starts nilPath)

theorem lastOrMore {tm q} {d : Dye} (h : Shift.Core tm q d) (nz : Bright d) {l : T} (bk : wall d l≠[]) {v w i j} (a : Next v i w j) (g : Starts v) :
    (w=[] ∧ j=i+1 ∧ Run tm (frame q d l v i) (terminal q d l i)) ∨
    (Starts w ∧ Run tm (frame q d l v i) (frame q d l w j)) := by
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
    · rw [e];exact .inl ⟨rfl,rfl,single h nz l 0 i⟩
    exact .inr ⟨firstOpen e,balanced h nz l p e 0 i⟩
  | @child u n p k w c =>
    obtain ⟨x,z,r⟩ := positive h nz l bk u n p 0 i
    right
    constructor
    · cases u with
      | nil => cases b
      | cons x u => cases b; exact ⟨_,rfl⟩
    rw [push_app,sameCopy c z]
    exact r

theorem stepsPath {tm q} {d : Dye} (h : Shift.Core tm q d) (nz : Bright d) {l : T} (bk : wall d l≠[]) {v k z} (r : Path v k z) (g : Starts v) :
    ∃ j,z=j+1 ∧ Run tm (frame q d l v k) (terminal q d l j) := by
  induction r with
  | terminal => obtain ⟨t,d⟩ := g;cases d
  | step a b ih =>
    rcases lastOrMore h nz bk a g with ⟨e,p,s⟩|⟨f,t⟩
    · exact ⟨_,(nilPath b e).symm.trans p,s⟩
    obtain ⟨j,e,r⟩ := ih f
    exact ⟨_,e,t.trans r⟩

theorem runPath {tm q} {d : Dye} (h : Shift.Core tm q d) (nz : Bright d) {l v k i}
    (a : wall d l ≠ []) (p : Path v k (i+1)) (g : Starts v) :
    Run tm (frame q d l v k) (terminal q d l i) := by
  obtain ⟨j,e,r⟩ := stepsPath h nz a p g
  cases Nat.succ.inj e
  exact r

end BB.Cut.Back
