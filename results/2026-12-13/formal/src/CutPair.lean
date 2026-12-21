import CutCycle
import DyckForest
namespace BB.Cut
open Pairs (Run stay)
open Dyck (enc Forest node)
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

theorem zero (p : Forest) (k : Nat) :
    Run tm (edge q (2::push [6] (enc p)) k) (edge q (push [6] (enc p)) (k+1)) := by
  have e := matchWord h p [6] k
  have a := (lr h.E6 [] _).trans (east h.F4 h.F5 [] (enc p) (0::rep (k+1) 1 []))
  have b := (rl h.F0 (buf [] (enc p)) _).trans (west h.G4 h.G5 [] (enc p) (3::rep (k+1) 1 []))
  have c := (lr h.G0 [] _).trans (drain h [6] (enc p) (k+1))
  exact ((e.trans a).trans b).trans c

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

end BB.Cut
