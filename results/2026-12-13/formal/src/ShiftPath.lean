import ShiftRound
namespace BB.Cut.Shift
open Pairs (Run)
open Pairs.Instr (Stops stopOfRun paid)
open Compressed66 (count countRep score)
open One (Starts nilPath)

theorem lastOrMore {tm q} {d : Dye} (h : Core tm q d) (nz : Bright d) {v w i j} (a : Next v i w j) (g : Starts v) :
    (w=[] ∧ j=i+1 ∧ Run tm (frame q d v i) (terminal q d i)) ∨
    (Starts w ∧ Run tm (frame q d v i) (frame q d w j)) := by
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
    · rw [e];exact .inl ⟨rfl,rfl,single h nz 0 i⟩
    exact .inr ⟨firstOpen e,balanced h nz p e 0 i⟩
  | @child u n p k w c =>
    obtain ⟨x,z,r⟩ := positive h nz u n p 0 i
    right
    constructor
    · cases u with
      | nil => cases b
      | cons x u => cases b; exact ⟨_,rfl⟩
    rw [push_app,sameCopy c z]
    exact r

theorem runPath {tm q} {d : Dye} (h : Core tm q d) (nz : Bright d) {v k z} (r : Path v k z) (g : Starts v) :
    ∃ j,z=j+1 ∧ Run tm (frame q d v k) (terminal q d j) := by
  induction r with
  | terminal => obtain ⟨t,d⟩ := g;cases d
  | step a b ih =>
    rcases lastOrMore h nz a g with ⟨e,p,s⟩|⟨f,t⟩
    · exact ⟨_,(nilPath b e).symm.trans p,s⟩
    obtain ⟨j,e,r⟩ := ih f
    exact ⟨_,e,t.trans r⟩

theorem points (q : Label) (d : Dye) (j : Nat) : score (terminal q d j) = j+1+(if d.wall=0 then 0 else 1) := by
  change count (cons0 d.wall [])+0+count (rep (j+1) 1 [])=_
  rw [countRep (s:=1) (by decide)]
  cases e : d.wall <;> simp [cons0,count] <;> omega

theorem conditional {tm q} {d : Dye} (h : Core tm q d) (nz : Bright d) {v k z n}
    (boot : Reaches tm initConfig (frame q d v k) n) (g : Starts v)
    (stop : tm q.H 0 = none) (p : Path v k z) :
    ∃ j t,z=j+1 ∧ Stops tm (n+t) (terminal q d j) ∧ score (terminal q d j)=z+(if d.wall=0 then 0 else 1) ∧ score (terminal q d j)≤n+t := by
  obtain ⟨j,rfl,t,r⟩ := runPath h nz p g
  have a : paid tm (terminal q d j)=none := by
    change (Option.bind (tm q.H 0) fun _ => step tm (terminal q d j))=none
    rw [stop];rfl
  obtain ⟨b,c⟩ := stopOfRun (reaches_trans boot r) (by exact nofun) a
  exact ⟨j,t,rfl,b,points q d j,c⟩

end BB.Cut.Shift
