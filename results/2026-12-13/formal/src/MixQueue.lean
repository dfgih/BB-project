import MixBase
namespace BB.Cut.Mix
open Shift (rrN lrN grow0N)
open Pairs (Run stay)
variable {tm : TM} {q : Label} {d : Dye} (h : Core tm q d) (nz : Bright d)
include h nz

theorem advance (l : T) (bk : l≠[]) (v : W) (k : Nat) (x : Bool) :
    Run tm (live q l (x::v) (k+1)) (live q (raw d x::l) (v++[x]) k) := by
  unfold live
  rw [queue_app]
  cases x
  · have a := (rrBack h.H5 l bk _).trans (east nz h.C4 h.C5 (d.e::l) v (1::rep k 1 []))
    have b := (rl h.C1 (Shift.buf d.toDye (d.e::l) v) _).trans (Shift.west h.E4 h.E5 (d.e::l) v (5::rep k 1 []))
    exact (a.trans b).trans (lr h.E1 l _)
  · have a := (rrBack h.H4 l bk _).trans (east nz h.F4 h.F5 (d.g::l) v (1::rep k 1 []))
    have b := (rl h.F1 (Shift.buf d.toDye (d.g::l) v) _).trans (Shift.west h.G4 h.G5 (d.g::l) v (4::rep k 1 []))
    exact (a.trans b).trans (lrN h.G6 nz.op l _)

theorem unpaidOpen (l : T) (bk : l≠[]) (v : W) :
    Run tm (live q l (true::v) 0) (sealedQ q (d.op::l) v 0) := by
  have a := (rrBack h.H4 l bk _).trans (east nz h.F4 h.F5 (d.g::l) v [])
  have b := (turn0 h.F0 (Shift.buf d.toDye (d.g::l) v)).trans (Shift.west h.G4 h.G5 (d.g::l) v [3])
  exact (a.trans b).trans (lrN h.G6 nz.op l _)

theorem unpaidClose (l : T) (bk : l≠[]) (v : W) :
    Run tm (live q l (false::v) 0) (sealedQ q (3::l) (v++[false]) 0) := by
  unfold sealedQ
  rw [queue_app]
  have a := (rrBack h.H5 l bk _).trans (east nz h.C4 h.C5 (d.e::l) v [])
  have b := (grow0N h.C0 nz.y (Shift.buf d.toDye (d.e::l) v)).trans (turn0 h.F0 _)
  have c := (ll h.G5 (Shift.buf d.toDye (d.e::l) v) [3]).trans (Shift.west h.G4 h.G5 (d.e::l) v [5,3])
  exact ((a.trans b).trans c).trans (lr h.G1 l _)

theorem drainOne (l : T) (bk : l≠[]) (v : W) (k : Nat) (x : Bool) :
    Run tm (sealedQ q l (x::v) k) (sealedQ q (raw d x::l) v k) := by
  cases x
  · have a := (rrBack h.H5 l bk _).trans (east nz h.C4 h.C5 (d.e::l) v (3::rep k 1 []))
    have b := (rl h.C3 (Shift.buf d.toDye (d.e::l) v) _).trans (Shift.west h.E4 h.E5 (d.e::l) v (3::rep k 1 []))
    exact (a.trans b).trans (lr h.E1 l _)
  · have a := (rrBack h.H4 l bk _).trans (east nz h.F4 h.F5 (d.g::l) v (3::rep k 1 []))
    have b := (rl h.F3 (Shift.buf d.toDye (d.g::l) v) _).trans (Shift.west h.G4 h.G5 (d.g::l) v (3::rep k 1 []))
    exact (a.trans b).trans (lrN h.G6 nz.op l _)

theorem drain (l : T) (bk : l≠[]) (v : W) (k : Nat) :
    Run tm (sealedQ q l v k) (edge q (push d l v) k) := by
  induction v generalizing l with
  | nil => exact rl h.H3 l (rep k 1 [])
  | cons x v ih =>
    rw [push_cons]
    exact (drainOne h nz l bk v k x).trans (ih _ (by simp))

theorem fromG (l : T) (v : W) (k : Nat) (dest : Config)
    (a : Run tm (live q l (false::v) k) dest) (sz : dest.cur≠5)
    :
    Run tm (L q.G (3::l) (queue v (rep k 1 []))) dest := by
  obtain ⟨n,r⟩ := a
  cases n with
  | zero =>
    change some (live q l (false::v) k) = some dest at r
    cases r
    exact (sz rfl).elim
  | succ n =>
    have g : step tm (live q l (false::v) k) =
        step tm (L q.G (3::l) (queue v (rep k 1 []))) := by
      simp only [live,queue_cons,show mark false=5 by rfl]
      generalize queue v (rep k 1 []) = t
      cases t <;> simp [step,L,R,Pairs.left,Pairs.right,mkCfgR,h.H5,h.G3]
    refine ⟨n+1,?_⟩
    unfold Reaches at *
    rw [steps,g] at r
    rw [steps]
    exact r

theorem advanceMany (l : T) (bk : l≠[]) (v : W) (k : Nat) (ne : v≠[]) :
    ∃ a w : W, a.length=k ∧ w≠[] ∧ v++a=a++w ∧
      Run tm (live q l v k) (live q (push d l a) w 0) := by
  induction k generalizing l v with
  | zero => exact ⟨[],v,rfl,ne,by simp,stay _⟩
  | succ k ih =>
    cases v with
    | nil => contradiction
    | cons x v =>
      obtain ⟨a,w,p,n,e,t⟩ := ih (raw d x::l) (by simp) (v++[x]) (by simp)
      refine ⟨x::a,w,by simp [p],n,?_,?_⟩
      · simpa [List.append_assoc] using congrArg (List.cons x) e
      rw [push_cons]
      exact (advance h nz l bk v k x).trans t

theorem truncate (l : T) (bk : l≠[]) (v : W) (i : Nat) (ne : v≠[]) :
    ∃ w : W, Copied v i w ∧ Run tm (live q l v i) (edge q (push d l w) 0) := by
  obtain ⟨a,z,rfl,n,e,r⟩ := advanceMany h nz l bk v i ne
  have hv : 0<v.length := by cases v <;> simp_all
  cases z with
  | nil => contradiction
  | cons x b =>
    cases x
    · refine ⟨_,copyClose e hv,?_⟩
      rw [push_app,push_cons]
      exact (r.trans (unpaidClose h nz _ (pushNe bk a) b)).trans (drain h nz _ (by simp) _ 0)
    · refine ⟨_,copyOpen e hv,?_⟩
      rw [push_app,push_cons]
      exact (r.trans (unpaidOpen h nz _ (pushNe bk a) b)).trans (drain h nz _ (by simp) _ 0)

end BB.Cut.Mix
