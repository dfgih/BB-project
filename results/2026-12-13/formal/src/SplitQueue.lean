import SplitBase
namespace BB.Cut.Split
open Mix (rrBack)
open Pairs (Run stay)
variable {tm : TM} {q : Label} {aux wallInk : Nat} (h : Core tm q aux wallInk)
include h

theorem advance (l : T) (bk : l≠[]) (v : W) (k : Nat) (x : Bool) :
    Run tm (hot q l (x::v) (k+1)) (hot q (Mix.raw (ink wallInk) x::l) (v++[x]) k) := by
  unfold hot
  rw [seq_app]
  cases x
  · have a := (rrBack h.H2 l bk _).trans (east h.C4 h.C2 (3::l) v (1::rep k 1 []))
    have b := (rl h.C1 (temp (3::l) v) _).trans (west h.X1 h.X4 (3::l) v (2::rep k 1 []))
    exact (a.trans b).trans (lr h.X3 l _)
  · have a := (rrBack h.H4 l bk _).trans (east h.F4 h.F2 (0::l) v (1::rep k 1 []))
    have b := (rl h.F1 (temp (0::l) v) _).trans (west h.G1 h.G4 (0::l) v (4::rep k 1 []))
    exact (a.trans b).trans (lr h.G0 l _)

theorem unpaidOpen (l : T) (bk : l≠[]) (v : W) :
    Run tm (hot q l (true::v) 0) (tailQ q (1::l) v 0) := by
  have a := (rrBack h.H4 l bk _).trans (east h.F4 h.F2 (0::l) v [])
  have b := (turn0 h.F0 (temp (0::l) v)).trans (west h.G1 h.G4 (0::l) v [3])
  exact (a.trans b).trans (lr h.G0 l _)

theorem unpaidClose (l : T) (bk : l≠[]) (v : W) :
    Run tm (hot q l (false::v) 0) (tailQ q (3::l) (v++[false]) 0) := by
  unfold tailQ
  rw [seq_app]
  have a := (rrBack h.H2 l bk _).trans (east h.C4 h.C2 (3::l) v [])
  have b := (grow0 h.C0 (temp (3::l) v)).trans (turn0 h.F0 _)
  have c := (ll h.G4 (temp (3::l) v) [3]).trans (west h.G1 h.G4 (3::l) v [2,3])
  have d := (lr h.G3 l (seq v [2,3])).trans (east h.C4 h.C2 (3::l) v [2,3])
  have e := (rr h.C2 (temp (3::l) v) [3]).trans (rl h.C3 (4::temp (3::l) v) [])
  have f := (ll h.X4 (temp (3::l) v) [3]).trans (west h.X1 h.X4 (3::l) v [2,3])
  exact ((((((a.trans b).trans c).trans d).trans e).trans f).trans (lr h.X3 l _))

theorem drainOne (l : T) (bk : l≠[]) (v : W) (k : Nat) (x : Bool) :
    Run tm (tailQ q l (x::v) k) (tailQ q (Mix.raw (ink wallInk) x::l) v k) := by
  cases x
  · have a := (rrBack h.H2 l bk _).trans (east h.C4 h.C2 (3::l) v (3::rep k 1 []))
    have b := (rl h.C3 (temp (3::l) v) _).trans (west h.X1 h.X4 (3::l) v (3::rep k 1 []))
    exact (a.trans b).trans (lr h.X3 l _)
  · have a := (rrBack h.H4 l bk _).trans (east h.F4 h.F2 (0::l) v (3::rep k 1 []))
    have b := (rl h.F3 (temp (0::l) v) _).trans (west h.G1 h.G4 (0::l) v (3::rep k 1 []))
    exact (a.trans b).trans (lr h.G0 l _)

theorem drain (l : T) (bk : l≠[]) (v : W) (k : Nat) :
    Run tm (tailQ q l v k) (edge q (Mix.push (ink wallInk) l v) k) := by
  induction v generalizing l with
  | nil => exact rl h.H3 l (rep k 1 [])
  | cons x v ih =>
    rw [Mix.push_cons]
    exact (drainOne h l bk v k x).trans (ih _ (by simp))

theorem fromG (l : T) (v : W) (k : Nat) (dest : Config)
    (a : Run tm (hot q l (false::v) k) dest) (sz : dest.cur≠2)
    :
    Run tm (L q.G (3::l) (seq v (rep k 1 []))) dest := by
  obtain ⟨n,r⟩ := a
  cases n with
  | zero =>
    change some (hot q l (false::v) k) = some dest at r
    cases r
    exact (sz rfl).elim
  | succ n =>
    have g : step tm (hot q l (false::v) k) =
        step tm (L q.G (3::l) (seq v (rep k 1 []))) := by
      simp only [hot,seq_cons,show op false=2 by rfl]
      generalize seq v (rep k 1 []) = t
      cases t <;> simp [step,L,R,Pairs.left,Pairs.right,mkCfgR,h.H2,h.G3]
    refine ⟨n+1,?_⟩
    unfold Reaches at *
    rw [steps,g] at r
    rw [steps]
    exact r

theorem advanceMany (l : T) (bk : l≠[]) (v : W) (k : Nat) (ne : v≠[]) :
    ∃ a w : W, a.length=k ∧ w≠[] ∧ v++a=a++w ∧
      Run tm (hot q l v k) (hot q (Mix.push (ink wallInk) l a) w 0) := by
  induction k generalizing l v with
  | zero => exact ⟨[],v,rfl,ne,by simp,stay _⟩
  | succ k ih =>
    cases v with
    | nil => contradiction
    | cons x v =>
      obtain ⟨a,w,p,n,e,t⟩ := ih (Mix.raw (ink wallInk) x::l) (by simp) (v++[x]) (by simp)
      refine ⟨x::a,w,by simp [p],n,?_,?_⟩
      · simpa [List.append_assoc] using congrArg (List.cons x) e
      rw [Mix.push_cons]
      exact (advance h l bk v k x).trans t

theorem truncate (l : T) (bk : l≠[]) (v : W) (i : Nat) (ne : v≠[]) :
    ∃ w : W, Copied v i w ∧ Run tm (hot q l v i) (edge q (Mix.push (ink wallInk) l w) 0) := by
  obtain ⟨a,z,rfl,n,e,r⟩ := advanceMany h l bk v i ne
  have hv : 0<v.length := by cases v <;> simp_all
  cases z with
  | nil => contradiction
  | cons x b =>
    cases x
    · refine ⟨_,copyClose e hv,?_⟩
      rw [Mix.push_app,Mix.push_cons]
      exact (r.trans (unpaidClose h _ (Mix.pushNe bk a) b)).trans (drain h _ (by simp) _ 0)
    · refine ⟨_,copyOpen e hv,?_⟩
      rw [Mix.push_app,Mix.push_cons]
      exact (r.trans (unpaidOpen h _ (Mix.pushNe bk a) b)).trans (drain h _ (by simp) _ 0)

end BB.Cut.Split
