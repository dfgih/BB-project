import ShiftQueue
namespace BB.Cut.Shift
open Pairs (Run stay)
open Dyck (enc Forest node DyckPrefix cut)
variable {tm : TM} {q : Label} {d : Dye} (h : Core tm q d) (nz : Bright d)
include h nz

theorem pair (p : Forest) (l r : T) :
    Run tm (L q.E (push l (enc p)) r) (L q.E l (queue (enc p) r)) := by
  induction p generalizing l r with
  | nil => exact stay _
  | snoc p c ip ic =>
    let a := push l (enc p)
    have f := (ll h.E3 (push (2::a) (enc c)) r).trans (ic (2::a) (1::r))
    have g := (lrN h.E2 nz.x a _).trans (east nz h.C4 h.C5 (d.x::a) (enc c) (1::r))
    have b := (rl h.C1 (buf d (d.x::a) (enc c)) r).trans (west h.E4 h.E5 (d.x::a) (enc c) (5::r))
    have t := (ll h.E4 a (queue (enc c) (5::r))).trans (ip l (4::queue (enc c) (5::r)))
    simpa [enc,node,raw,mark,a] using ((f.trans g).trans b).trans t

theorem strip (l : T) (e k : Nat) :
    Run tm (edge q (rep e 3 l) k) (edge q l (k+e)) := by
  induction e generalizing k with
  | zero => exact stay _
  | succ e ih =>
    rw [show k+e.succ=k+1+e by omega]
    exact (ll h.H3 (rep e 3 l) _).trans (ih _)

theorem matchWord (p : Forest) (l : T) (k : Nat) :
    Run tm (edge q (2::push l (enc p)) k)
      (L q.E l (queue (enc p) (0::rep (k+1) 1 []))) := by
  exact (ll h.H2 (push l (enc p)) (rep (k+1) 1 [])).trans (pair h nz p l _)

theorem openRun (l r : T) (n : Nat) :
    Run tm (L q.G (rep n 2 l) r) (L q.G l (rep n 4 r)) := by
  induction n generalizing r with
  | zero => exact stay _
  | succ n ih =>
    rw [rep_succ n 4 r,←rep_snoc_one]
    exact (ll h.G2 (rep n 2 l) _).trans (ih _)

theorem fill (l : T) (p : Forest) (k : Nat) :
    Run tm (edge q (2::push (2::l) (enc p)) k)
      (L q.G l (4::queue (enc p) (5::4::rep k 1 []))) := by
  have e := matchWord h nz p (2::l) k
  have a := (lrN h.E2 nz.x l _).trans (east nz h.C4 h.C5 (d.x::l) (enc p) (0::1::rep k 1 []))
  let u := buf d (d.x::l) (enc p)
  have b := (rrN h.C0 nz.y u (1::rep k 1 [])).trans (rl h.F1 (d.y::u) (rep k 1 []))
  have c := (ll h.G5 u (4::rep k 1 [])).trans (west h.G4 h.G5 (d.x::l) (enc p) (5::4::rep k 1 []))
  exact (((e.trans a).trans b).trans c).trans (ll h.G4 _ _)
omit h nz in
theorem proper (q : Label) (l : T) (v : W) (ne : v≠[]) : (edge q (push l v) 0).cur≠5 := by
  unfold edge push
  have e : v.reverse≠[] := by simpa using ne
  cases g : v.reverse with
  | nil => contradiction
  | cons b s => cases b <;> simp [L,Pairs.left,raw]

theorem positive (u : W) (n : Nat) (p : Forest) (e k : Nat) :
    ∃ w, Copied (periodOf n p) (k+e) w ∧
      Run tm (start q d (u++segment n p) e k) (edge q (push (wall d) (u++w)) 0) := by
  let v := (List.replicate (n+1) true ++ enc p) ++ [false,true]
  let l := push (wall d) u
  obtain ⟨w,z,a⟩ := truncate h nz l (false::v) (k+e) (by simp)
  refine ⟨w,z,?_⟩
  have nw : w≠[] := by
    intro eq
    have t := z.1
    rw [eq] at t
    simp at t
    omega
  have pr := proper q (wall d) (u++w) (by simp [nw])
  rw [push_app] at pr
  have g := fromG h nz l v _ _ a pr
  have t := fill h nz (rep n 2 (3::l)) p (k+e)
  have y := openRun h nz (3::l) (4::queue (enc p) (5::4::rep (k+e) 1 [])) n
  rw [rep_snoc_one] at y
  have f : queue v (rep (k+e) 1 []) = 4::rep n 4 (queue (enc p) (5::4::rep (k+e) 1 [])) := by
    dsimp only [v]
    rw [queue_app,queue_app,markOpens]
    rfl
  rw [f] at g
  apply (strip h nz _ e k).trans
  simp only [segment,push_app,push_cons,rawOpens,rep_succ]
  exact (t.trans y).trans g

omit h nz in
theorem firstOpen {p : Forest} (ne : enc p≠[]) : ∃ v,enc p=true::v := by
  rcases starts p with e|g
  · contradiction
  · exact g

omit nz in
theorem wallStep (r : T) : Run tm (L q.E (wall d) r) (R q.H (wall d) r) := by
  have g := lr h.E6 [] r
  unfold wall
  cases e : d.wall <;> rw [e] at g <;> exact g

theorem single (e k : Nat) :
    Run tm (start q d [] e k) (terminal q d (k+e)) := by
  have g := (strip h nz (2::wall d) e k).trans (matchWord h nz .nil (wall d) (k+e))
  exact g.trans (wallStep h (0::rep (k+e+1) 1 []))

theorem firstSweep (v : W) (k : Nat) :
    Run tm (R q.H (wall d) (queue (true::v) (0::rep (k+1) 1 [])))
      (sealedQ q (2::wall d) v (k+1)) := by
  have a := (rrN h.H4 nz.g (wall d) _).trans (east nz h.F4 h.F5 (d.g::wall d) v (0::rep (k+1) 1 []))
  have b := (rl h.F0 (buf d (d.g::wall d) v) _).trans (west h.G4 h.G5 (d.g::wall d) v (3::rep (k+1) 1 []))
  exact (a.trans b).trans (lr h.G6 (wall d) _)

theorem balanced (p : Forest) (ne : enc p ≠ []) (e k : Nat) :
    Run tm (start q d (enc p) e k) (edge q (push (wall d) (enc p)) (k+e+1)) := by
  have g := (strip h nz (2::push (wall d) (enc p)) e k).trans (matchWord h nz p (wall d) (k+e))
  have z := g.trans (wallStep h (queue (enc p) (0::rep (k+e+1) 1 [])))
  obtain ⟨v,f⟩ := firstOpen ne
  rw [f] at z ⊢
  rw [push_cons]
  exact (z.trans (firstSweep h nz v (k+e))).trans (drain h nz _ v (k+e+1))

def Output (tm : TM) (q : Label) (d : Dye) (v : W) (e k : Nat) :=
    (v=[] ∧ Run tm (start q d v e k) (terminal q d (k+e))) ∨
    (v≠[] ∧ ∃ p, v=enc p ∧ Run tm (start q d v e k) (edge q (push (wall d) v) (k+e+1))) ∨
    ∃ u n p w, v=u++segment n p ∧ Copied (periodOf n p) (k+e) w ∧
      Run tm (start q d v e k) (edge q (push (wall d) (u++w)) 0)

theorem round {v : W} (s : Legal v) (e k : Nat) : Output tm q d v e k := by
  rcases partition s with ⟨p,rfl⟩|⟨u,n,p,rfl⟩
  · by_cases d : enc p=[]
    · rw [d]; exact .inl ⟨rfl,single h nz e k⟩
    exact .inr (.inl ⟨d,p,rfl,balanced h nz p d e k⟩)
  obtain ⟨w,b,r⟩ := positive h nz u n p e k
  exact .inr (.inr ⟨u,n,p,w,rfl,b,r⟩)

end BB.Cut.Shift
