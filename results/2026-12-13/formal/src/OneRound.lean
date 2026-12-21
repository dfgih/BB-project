import OneBase
namespace BB.Cut.One
open Pairs (Run stay)
open Dyck (enc Forest node DyckPrefix cut)
variable {tm : TM} {q : Label} (h : Core tm q)
include h

theorem pair (p : Forest) (l r : T) :
    Run tm (L q.E (push l (enc p)) r) (L q.E l (queue (enc p) r)) := by
  induction p generalizing l r with
  | nil => exact stay _
  | snoc p c ip ic =>
    let a := push l (enc p)
    have f := (ll h.E3 (push (2::a) (enc c)) r).trans (ic (2::a) (1::r))
    have g := (lr h.E2 a _).trans (east h.C4 h.C5 (4::a) (enc c) (1::r))
    have b := (rl h.C1 (buf (4::a) (enc c)) r).trans (west h.E4 h.E5 (4::a) (enc c) (5::r))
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
  exact (ll h.H2 (push l (enc p)) (rep (k+1) 1 [])).trans (pair h p l _)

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
  have e := matchWord h p (2::l) k
  have a := (lr h.E2 l _).trans (east h.C4 h.C5 (4::l) (enc p) (0::1::rep k 1 []))
  let u := buf (4::l) (enc p)
  have b := (rr h.C0 u (1::rep k 1 [])).trans (rl h.F1 (5::u) (rep k 1 []))
  have c := (ll h.G5 u (4::rep k 1 [])).trans (west h.G4 h.G5 (4::l) (enc p) (5::4::rep k 1 []))
  exact (((e.trans a).trans b).trans c).trans (ll h.G4 _ _)
theorem positive (u : W) (n : Nat) (p : Forest) (e k : Nat) :
    ∃ w, Copied (periodOf n p) (k+e) w ∧
      Run tm (start q (u++segment n p) e k) (edge q (push [6] (u++w)) 0) := by
  let v := (List.replicate (n+1) true ++ enc p) ++ [false,true]
  let l := push [6] u
  obtain ⟨w,z,a⟩ := truncate h l (false::v) (k+e) (by simp)
  refine ⟨w,z,?_⟩
  have pr := proper q (u++w)
  rw [push_app] at pr
  have g := fromG h l v _ _ a pr
  have t := fill h (rep n 2 (3::l)) p (k+e)
  have y := openRun h (3::l) (4::queue (enc p) (5::4::rep (k+e) 1 [])) n
  rw [rep_snoc_one] at y
  have f : queue v (rep (k+e) 1 []) = 4::rep n 4 (queue (enc p) (5::4::rep (k+e) 1 [])) := by
    dsimp only [v]
    rw [queue_app,queue_app,markOpens]
    rfl
  rw [f] at g
  apply (strip h _ e k).trans
  simp only [segment,push_app,push_cons,rawOpens,rep_succ]
  exact (t.trans y).trans g

omit h in
theorem firstOpen {p : Forest} (ne : enc p≠[]) : ∃ v,enc p=true::v := by
  rcases starts p with e|g
  · contradiction
  · exact g

def terminal (q : Label) (k : Nat) := R q.H [6] (0::rep (k+1) 1 [])

theorem single (e k : Nat) :
    Run tm (start q [] e k) (terminal q (k+e)) := by
  have g := (strip h [2,6] e k).trans (matchWord h .nil [6] (k+e))
  exact g.trans (lr h.E6 [] (0::rep (k+e+1) 1 []))

theorem firstSweep (v : W) (k : Nat) :
    Run tm (R q.H [6] (queue (true::v) (0::rep (k+1) 1 [])))
      (sealedQ q [2,6] v (k+1)) := by
  have a := (rr h.H4 [6] _).trans (east h.F4 h.F5 [6,6] v (0::rep (k+1) 1 []))
  have b := (rl h.F0 (buf [6,6] v) _).trans (west h.G4 h.G5 [6,6] v (3::rep (k+1) 1 []))
  exact (a.trans b).trans (lr h.G6 [6] _)

theorem balanced (p : Forest) (ne : enc p ≠ []) (e k : Nat) :
    Run tm (start q (enc p) e k) (edge q (push [6] (enc p)) (k+e+1)) := by
  have g := (strip h (2::push [6] (enc p)) e k).trans (matchWord h p [6] (k+e))
  have z := g.trans (lr h.E6 [] (queue (enc p) (0::rep (k+e+1) 1 [])))
  obtain ⟨v,f⟩ := firstOpen ne
  rw [f] at z ⊢
  rw [push_cons]
  exact (z.trans (firstSweep h v (k+e))).trans (drain h _ v (k+e+1))

def Output (tm : TM) (q : Label) (v : W) (e k : Nat) :=
    (v=[] ∧ Run tm (start q v e k) (terminal q (k+e))) ∨
    (v≠[] ∧ ∃ p, v=enc p ∧ Run tm (start q v e k) (edge q (push [6] v) (k+e+1))) ∨
    ∃ u n p w, v=u++segment n p ∧ Copied (periodOf n p) (k+e) w ∧
      Run tm (start q v e k) (edge q (push [6] (u++w)) 0)

theorem round {v : W} (s : Legal v) (e k : Nat) : Output tm q v e k := by
  rcases partition s with ⟨p,rfl⟩|⟨u,n,p,rfl⟩
  · by_cases d : enc p=[]
    · rw [d]; exact .inl ⟨rfl,single h e k⟩
    exact .inr (.inl ⟨d,p,rfl,balanced h p d e k⟩)
  obtain ⟨w,b,r⟩ := positive h u n p e k
  exact .inr (.inr ⟨u,n,p,w,rfl,b,r⟩)

end BB.Cut.One
