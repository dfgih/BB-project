import CutBase
namespace BB.Cut
open Pairs (Run stay)
def live (q : Label) (l : T) (v : W) (k : Nat) := R q.H l (queue v (rep k 1 []))
def sealedQ (q : Label) (l : T) (v : W) (k : Nat) := R q.H l (queue v (3::rep k 1 []))
def edge (q : Label) (l : T) (k : Nat) := L q.H l (rep (k+1) 1 [])

variable {tm : TM} {q : Label} (h : Core tm q)
include h

theorem advance (l : T) (v : W) (k : Nat) (x : Bool) :
    Run tm (live q l (x::v) (k+1)) (live q (raw x::l) (v++[x]) k) := by
  unfold live
  rw [queue_app]
  cases x
  · have a := (rr h.H5 l _).trans (east h.C4 h.C5 (1::l) v (1::rep k 1 []))
    have b := (rl h.C1 (buf (1::l) v) _).trans (west h.E4 h.E5 (1::l) v (5::rep k 1 []))
    exact (a.trans b).trans (lr h.E1 l _)
  · have a := (rr h.H4 l _).trans (east h.F4 h.F5 (6::l) v (1::rep k 1 []))
    have b := (rl h.F1 (buf (6::l) v) _).trans (west h.G4 h.G5 (6::l) v (4::rep k 1 []))
    exact (a.trans b).trans (lr h.G6 l _)

theorem unpaidOpen (l : T) (v : W) :
    Run tm (live q l (true::v) 0) (sealedQ q (2::l) v 0) := by
  have a := (rr h.H4 l _).trans (east h.F4 h.F5 (6::l) v [])
  have b := (turn0 h.F0 (buf (6::l) v)).trans (west h.G4 h.G5 (6::l) v [3])
  exact (a.trans b).trans (lr h.G6 l _)

theorem unpaidClose (l : T) (v : W) :
    Run tm (live q l (false::v) 0) (sealedQ q (3::l) (v++[false]) 0) := by
  unfold sealedQ
  rw [queue_app]
  have a := (rr h.H5 l _).trans (east h.C4 h.C5 (1::l) v [])
  have b := (grow0 h.C0 (buf (1::l) v)).trans (turn0 h.F0 _)
  have c := (ll h.G5 (buf (1::l) v) [3]).trans (west h.G4 h.G5 (1::l) v [5,3])
  exact ((a.trans b).trans c).trans (lr h.G1 l _)

theorem drainOne (l : T) (v : W) (k : Nat) (x : Bool) :
    Run tm (sealedQ q l (x::v) k) (sealedQ q (raw x::l) v k) := by
  cases x
  · have a := (rr h.H5 l _).trans (east h.C4 h.C5 (1::l) v (3::rep k 1 []))
    have b := (rl h.C3 (buf (1::l) v) _).trans (west h.E4 h.E5 (1::l) v (3::rep k 1 []))
    exact (a.trans b).trans (lr h.E1 l _)
  · have a := (rr h.H4 l _).trans (east h.F4 h.F5 (6::l) v (3::rep k 1 []))
    have b := (rl h.F3 (buf (6::l) v) _).trans (west h.G4 h.G5 (6::l) v (3::rep k 1 []))
    exact (a.trans b).trans (lr h.G6 l _)

theorem drain (l : T) (v : W) (k : Nat) :
    Run tm (sealedQ q l v k) (edge q (push l v) k) := by
  induction v generalizing l with
  | nil => exact rl h.H3 l (rep k 1 [])
  | cons x v ih =>
    rw [push_cons]
    exact (drainOne h l v k x).trans (ih _)

theorem fromG (l : T) (v : W) (k : Nat) (d : Config)
    (a : Run tm (live q l (false::v) k) d) (sz : d.cur=2 ∨ d.cur=3 ∨ d.cur=6)
    :
    Run tm (L q.G (3::l) (queue v (rep k 1 []))) d := by
  obtain ⟨n,r⟩ := a
  cases n with
  | zero =>
    change some (live q l (false::v) k) = some d at r
    cases r
    change 5=2 ∨ 5=3 ∨ 5=6 at sz
    rcases sz with a|a|a <;> cases a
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

end BB.Cut
