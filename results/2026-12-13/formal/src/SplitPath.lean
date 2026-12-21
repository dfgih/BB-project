import SplitRound
namespace BB.Cut.Split
open Mix (rrBack)
open Pairs (Run)
open Pairs.Instr (Stops stopOfRun paid)
open Compressed66 (count countRep score)
open One (Starts nilPath)

theorem lastOrMore {tm q} {aux wallInk : Nat} (h : Core tm q aux wallInk) {l : T} (bk : Mix.wall (ink wallInk) l≠[]) {v w i j} (a : Next v i w j) (g : Starts v) :
    (w=[] ∧ j=i+1 ∧ Run tm (Mix.frame q (ink wallInk) l v i) (Mix.terminal q (ink wallInk) l i)) ∨
    (Starts w ∧ Run tm (Mix.frame q (ink wallInk) l v i) (Mix.frame q (ink wallInk) l w j)) := by
  unfold Mix.frame
  obtain ⟨t,b⟩ := g
  cases a with
  | close v k =>
    right
    constructor
    · cases w with
      | nil => cases b
      | cons x v => cases b; exact ⟨_,rfl⟩
    rw [Mix.push_app]
    exact ll h.H3 _ (rep (i+1) 1 [])
  | root p k =>
    rw [Mix.push_app]
    by_cases e : Dyck.enc p=[]
    · rw [e];exact .inl ⟨rfl,rfl,single h l 0 i⟩
    exact .inr ⟨firstOpen e,balanced h l bk p e 0 i⟩
  | @child u n p k w c =>
    obtain ⟨x,z,r⟩ := positive h l bk u n p 0 i
    right
    constructor
    · cases u with
      | nil => cases b
      | cons x u => cases b; exact ⟨_,rfl⟩
    rw [Mix.push_app,sameCopy c z]
    exact r

theorem stepsPath {tm q} {aux wallInk : Nat} (h : Core tm q aux wallInk) {l : T} (bk : Mix.wall (ink wallInk) l≠[]) {v k z} (r : Path v k z) (g : Starts v) :
    ∃ j,z=j+1 ∧ Run tm (Mix.frame q (ink wallInk) l v k) (Mix.terminal q (ink wallInk) l j) := by
  induction r with
  | terminal => obtain ⟨t,d⟩ := g;cases d
  | step a b ih =>
    rcases lastOrMore h bk a g with ⟨e,p,s⟩|⟨f,t⟩
    · exact ⟨_,(nilPath b e).symm.trans p,s⟩
    obtain ⟨j,e,r⟩ := ih f
    exact ⟨_,e,t.trans r⟩

theorem runPath {tm q} {aux wallInk : Nat} (h : Core tm q aux wallInk) {l v k i}
    (a : Mix.wall (ink wallInk) l ≠ []) (p : Path v k (i+1)) (g : Starts v) :
    Run tm (Mix.frame q (ink wallInk) l v k) (Mix.terminal q (ink wallInk) l i) := by
  obtain ⟨j,e,r⟩ := stepsPath h a p g
  cases Nat.succ.inj e
  exact r

end BB.Cut.Split
