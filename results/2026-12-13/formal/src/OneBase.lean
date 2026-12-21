import CutPath
/- Single-root exit. See CutBase for source attributions. -/
namespace BB.Cut.One
open Pairs (Run stay)
structure Core (tm : TM) (q : Label) : Prop where
  C0 : tm q.C 0 = some ⟨5, .R, some q.F⟩
  C1 : tm q.C 1 = some ⟨5, .L, some q.E⟩
  C3 : tm q.C 3 = some ⟨3, .L, some q.E⟩
  C4 : tm q.C 4 = some ⟨4, .R, some q.C⟩
  C5 : tm q.C 5 = some ⟨5, .R, some q.C⟩
  E1 : tm q.E 1 = some ⟨3, .R, some q.H⟩
  E2 : tm q.E 2 = some ⟨4, .R, some q.C⟩
  E3 : tm q.E 3 = some ⟨1, .L, some q.E⟩
  E4 : tm q.E 4 = some ⟨4, .L, some q.E⟩
  E5 : tm q.E 5 = some ⟨5, .L, some q.E⟩
  E6 : tm q.E 6 = some ⟨6, .R, some q.H⟩
  F0 : tm q.F 0 = some ⟨3, .L, some q.G⟩
  F1 : tm q.F 1 = some ⟨4, .L, some q.G⟩
  F3 : tm q.F 3 = some ⟨3, .L, some q.G⟩
  F4 : tm q.F 4 = some ⟨4, .R, some q.F⟩
  F5 : tm q.F 5 = some ⟨5, .R, some q.F⟩

  G1 : tm q.G 1 = some ⟨3, .R, some q.H⟩
  G2 : tm q.G 2 = some ⟨4, .L, some q.G⟩
  G3 : tm q.G 3 = some ⟨1, .R, some q.C⟩
  G4 : tm q.G 4 = some ⟨4, .L, some q.G⟩
  G5 : tm q.G 5 = some ⟨5, .L, some q.G⟩
  G6 : tm q.G 6 = some ⟨2, .R, some q.H⟩
  H2 : tm q.H 2 = some ⟨0, .L, some q.E⟩
  H3 : tm q.H 3 = some ⟨1, .L, some q.H⟩
  H4 : tm q.H 4 = some ⟨6, .R, some q.F⟩
  H5 : tm q.H 5 = some ⟨1, .R, some q.C⟩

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

theorem advanceMany (l : T) (v : W) (k : Nat) (ne : v≠[]) :
    ∃ a w : W, a.length=k ∧ w≠[] ∧ v++a=a++w ∧
      Run tm (live q l v k) (live q (push l a) w 0) := by
  induction k generalizing l v with
  | zero => exact ⟨[],v,rfl,ne,by simp,stay _⟩
  | succ k ih =>
    cases v with
    | nil => contradiction
    | cons x v =>
      obtain ⟨a,w,p,n,e,t⟩ := ih (raw x::l) (v++[x]) (by simp)
      refine ⟨x::a,w,by simp [p],n,?_,?_⟩
      · simpa [List.append_assoc] using congrArg (List.cons x) e
      rw [push_cons]
      exact (advance h l v k x).trans t

theorem truncate (l : T) (v : W) (i : Nat) (ne : v≠[]) :
    ∃ w : W, Copied v i w ∧ Run tm (live q l v i) (edge q (push l w) 0) := by
  obtain ⟨a,z,rfl,n,e,r⟩ := advanceMany h l v i ne
  have hv : 0<v.length := by cases v <;> simp_all
  cases z with
  | nil => contradiction
  | cons x b =>
    cases x
    · refine ⟨_,copyClose e hv,?_⟩
      rw [push_app,push_cons]
      exact (r.trans (unpaidClose h _ b)).trans (drain h _ _ 0)
    · refine ⟨_,copyOpen e hv,?_⟩
      rw [push_app,push_cons]
      exact (r.trans (unpaidOpen h _ b)).trans (drain h _ _ 0)

end BB.Cut.One
