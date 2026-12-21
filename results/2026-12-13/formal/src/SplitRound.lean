import SplitQueue
namespace BB.Cut.Split
open Mix (rrBack)
open Pairs (Run stay)
open Dyck (enc Forest node DyckPrefix cut)
variable {tm : TM} {q : Label} {aux wallInk : Nat} (h : Core tm q aux wallInk)
include h

theorem pair (p : Forest) (l r : T) :
    Run tm (L q.E (Mix.push (ink wallInk) l (enc p)) r) (L q.E l (seq (enc p) r)) := by
  induction p generalizing l r with
  | nil => exact stay _
  | snoc p c ip ic =>
    let a := Mix.push (ink wallInk) l (enc p)
    have f := (ll h.E3 (Mix.push (ink wallInk) (1::a) (enc c)) r).trans (ic (1::a) (1::r))
    have g := (lr h.E1 a _).trans (east h.C4 h.C2 (2::a) (enc c) (1::r))
    have b := (rl h.C1 (temp (2::a) (enc c)) r).trans (west h.X1 h.X4 (2::a) (enc c) (2::r))
    have t := (ll h.X2 a (seq (enc c) (2::r))).trans (ip l (4::seq (enc c) (2::r)))
    simpa [enc,node,Mix.raw,ink,op,a] using ((f.trans g).trans b).trans t

theorem strip (l : T) (e k : Nat) :
    Run tm (edge q (rep e 3 l) k) (edge q l (k+e)) := by
  induction e generalizing k with
  | zero => exact stay _
  | succ e ih =>
    rw [show k+e.succ=k+1+e by omega]
    exact (ll h.H3 (rep e 3 l) _).trans (ih _)

theorem matchWord (p : Forest) (l : T) (k : Nat) :
    Run tm (edge q (1::Mix.push (ink wallInk) l (enc p)) k)
      (L q.E l (seq (enc p) (0::rep (k+1) 1 []))) := by
  exact (ll h.H1 (Mix.push (ink wallInk) l (enc p)) (rep (k+1) 1 [])).trans (pair h p l _)

theorem openRun (l r : T) (n : Nat) :
    Run tm (L q.G (rep n 1 l) r) (L q.G l (rep n 4 r)) := by
  induction n generalizing r with
  | zero => exact stay _
  | succ n ih =>
    rw [rep_succ n 4 r,←rep_snoc_one]
    exact (ll h.G1 (rep n 1 l) _).trans (ih _)

theorem fill (l : T) (p : Forest) (k : Nat) :
    Run tm (edge q (1::Mix.push (ink wallInk) (1::l) (enc p)) k)
      (L q.G l (4::seq (enc p) (2::4::rep k 1 []))) := by
  have e := matchWord h p (1::l) k
  have a := (lr h.E1 l _).trans (east h.C4 h.C2 (2::l) (enc p) (0::1::rep k 1 []))
  let u := temp (2::l) (enc p)
  have b := (rr h.C0 u (1::rep k 1 [])).trans (rl h.F1 (4::u) (rep k 1 []))
  have c := (ll h.G4 u (4::rep k 1 [])).trans (west h.G1 h.G4 (2::l) (enc p) (2::4::rep k 1 []))
  exact (((e.trans a).trans b).trans c).trans (ll h.G2 _ _)
omit h in
theorem proper (wallInk : Nat) (q : Label) (l : T) (v : W) (ne : v≠[]) : (edge q (Mix.push (ink wallInk) l v) 0).cur≠2 := by
  unfold edge Mix.push
  have e : v.reverse≠[] := by simpa using ne
  cases g : v.reverse with
  | nil => contradiction
  | cons b s => cases b <;> simp [L,Pairs.left,Mix.raw,ink]

theorem positive (ctx : T) (bk : Mix.wall (ink wallInk) ctx≠[]) (u : W) (n : Nat) (p : Forest) (e k : Nat) :
    ∃ w, Copied (periodOf n p) (k+e) w ∧
      Run tm (Mix.start q (ink wallInk) ctx (u++segment n p) e k) (edge q (Mix.push (ink wallInk) (Mix.wall (ink wallInk) ctx) (u++w)) 0) := by
  let v := (List.replicate (n+1) true ++ enc p) ++ [false,true]
  let l := Mix.push (ink wallInk) (Mix.wall (ink wallInk) ctx) u
  obtain ⟨w,z,a⟩ := truncate h l (Mix.pushNe bk u) (false::v) (k+e) (by simp)
  refine ⟨w,z,?_⟩
  have nw : w≠[] := by
    intro eq
    have t := z.1
    rw [eq] at t
    simp at t
    omega
  have pr := proper wallInk q (Mix.wall (ink wallInk) ctx) (u++w) (by simp [nw])
  rw [Mix.push_app] at pr
  have g := fromG h l v _ _ a pr
  have t := fill h (rep n 1 (3::l)) p (k+e)
  have y := openRun h (3::l) (4::seq (enc p) (2::4::rep (k+e) 1 [])) n
  rw [rep_snoc_one] at y
  have f : seq v (rep (k+e) 1 []) = 4::rep n 4 (seq (enc p) (2::4::rep (k+e) 1 [])) := by
    dsimp only [v]
    rw [seq_app,seq_app,opRun]
    rfl
  rw [f] at g
  apply (strip h _ e k).trans
  simp only [segment,Mix.push_app,Mix.push_cons,Mix.rawOpens,rep_succ]
  exact (t.trans y).trans g

omit h in
theorem firstOpen {p : Forest} (ne : enc p≠[]) : ∃ v,enc p=true::v := by
  rcases starts p with e|g
  · contradiction
  · exact g

theorem wallStep (ctx : T) (r : T) : Run tm (L q.E (Mix.wall (ink wallInk) ctx) r) (R q.H (Mix.wall (ink wallInk) ctx) r) := by
  have g := lr h.Ev ctx r
  unfold Mix.wall ink
  cases e : wallInk <;> rw [e] at g <;> cases ctx <;> exact g

theorem single (ctx : T) (e k : Nat) :
    Run tm (Mix.start q (ink wallInk) ctx [] e k) (Mix.terminal q (ink wallInk) ctx (k+e)) := by
  have g := (strip h (1::Mix.wall (ink wallInk) ctx) e k).trans (matchWord h .nil (Mix.wall (ink wallInk) ctx) (k+e))
  exact g.trans (wallStep h ctx (0::rep (k+e+1) 1 []))

theorem firstSweep (ctx : T) (bk : Mix.wall (ink wallInk) ctx≠[]) (v : W) (k : Nat) :
    Run tm (R q.H (Mix.wall (ink wallInk) ctx) (seq (true::v) (0::rep (k+1) 1 [])))
      (tailQ q (1::Mix.wall (ink wallInk) ctx) v (k+1)) := by
  have a := (rrBack h.H4 (Mix.wall (ink wallInk) ctx) bk _).trans (east h.F4 h.F2 (0::Mix.wall (ink wallInk) ctx) v (0::rep (k+1) 1 []))
  have b := (rl h.F0 (temp (0::Mix.wall (ink wallInk) ctx) v) _).trans (west h.G1 h.G4 (0::Mix.wall (ink wallInk) ctx) v (3::rep (k+1) 1 []))
  exact (a.trans b).trans (lr h.G0 (Mix.wall (ink wallInk) ctx) _)

theorem balanced (ctx : T) (bk : Mix.wall (ink wallInk) ctx≠[]) (p : Forest) (ne : enc p ≠ []) (e k : Nat) :
    Run tm (Mix.start q (ink wallInk) ctx (enc p) e k) (edge q (Mix.push (ink wallInk) (Mix.wall (ink wallInk) ctx) (enc p)) (k+e+1)) := by
  have g := (strip h (1::Mix.push (ink wallInk) (Mix.wall (ink wallInk) ctx) (enc p)) e k).trans (matchWord h p (Mix.wall (ink wallInk) ctx) (k+e))
  have z := g.trans (wallStep h ctx (seq (enc p) (0::rep (k+e+1) 1 [])))
  obtain ⟨v,f⟩ := firstOpen ne
  rw [f] at z ⊢
  rw [Mix.push_cons]
  exact (z.trans (firstSweep h ctx bk v (k+e))).trans (drain h _ (by simp) v (k+e+1))

end BB.Cut.Split
