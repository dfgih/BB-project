import CutPair
namespace BB.Cut
open Pairs (Run stay)
open Dyck (enc Forest node DyckPrefix cut)

def segment (n : Nat) (p : Forest) : W := false :: (List.replicate (n+1) true ++ enc p)
def periodOf (n : Nat) (p : Forest) := segment n p ++ [false,true]
def start (q : Label) (v : W) (e k : Nat) := edge q (rep e 3 (2::push [6] v)) k

theorem rawOpens (n : Nat) (l : T) : push l (List.replicate n true) = rep n 2 l := by
  unfold push
  rw [List.reverse_replicate]
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.map_cons,List.cons_append,ih];rfl
theorem markOpens (n : Nat) (l : T) : queue (List.replicate n true) l = rep n 4 l := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,rep,mark,ih]

theorem proper (q : Label) (v : W) :
    (edge q (push [6] v) 0).cur=2 ∨ (edge q (push [6] v) 0).cur=3 ∨
       (edge q (push [6] v) 0).cur=6 := by
  unfold edge push
  cases v.reverse with
  | nil => exact .inr (.inr rfl)
  | cons b t => cases b <;> simp [L,Pairs.left,raw]

variable {tm : TM} {q : Label} (h : Core tm q)
include h

theorem balanced (p : Forest) (e k : Nat) :
    Run tm (start q (enc p) e k) (edge q (push [6] (enc p)) (k+e+1)) :=
  (strip h _ e k).trans (zero h p _)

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

end BB.Cut
