import BackPath

namespace BB.Cut.Mix
open Pairs (Run stay)
open Shift (rrN lrN grow0N)
structure Dye extends Shift.Dye where
  op : Nat
structure Bright (d : Dye) : Prop where
  x : d.x≠0
  y : d.y≠0
  op : d.op≠0
  distinct : d.op≠5

def raw (d : Dye) (b : Bool) := if b then d.op else 3
def push (d : Dye) (l : T) (v : W) := v.reverse.map (raw d) ++ l
@[simp] theorem push_app (d : Dye) (l : T) (v w : W) : push d l (v++w) = push d (push d l v) w := by
  simp [push,List.reverse_append,List.append_assoc]
@[simp] theorem push_cons (d : Dye) (l : T) (x : Bool) (v : W) : push d l (x::v) = push d (raw d x::l) v := by
  simp [push,List.append_assoc]
@[simp] theorem push_nil (d : Dye) (l : T) : push d l [] = l := rfl
theorem rawOpens (d : Dye) (n : Nat) (l : T) : push d l (List.replicate n true) = rep n d.op l := by
  unfold push
  rw [List.reverse_replicate]
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.map_cons,List.cons_append,ih];rfl

structure Core (tm : TM) (q : Label) (d : Dye) : Prop where
  C0 : tm q.C 0 = some ⟨d.y, .R, some q.F⟩
  C1 : tm q.C 1 = some ⟨5, .L, some q.E⟩
  C3 : tm q.C 3 = some ⟨3, .L, some q.E⟩
  C4 : tm q.C 4 = some ⟨d.x, .R, some q.C⟩
  C5 : tm q.C 5 = some ⟨d.y, .R, some q.C⟩
  E1 : tm q.E d.e = some ⟨3, .R, some q.H⟩
  E2 : tm q.E d.op = some ⟨d.x, .R, some q.C⟩
  E3 : tm q.E 3 = some ⟨1, .L, some q.E⟩
  E4 : tm q.E d.x = some ⟨4, .L, some q.E⟩
  E5 : tm q.E d.y = some ⟨5, .L, some q.E⟩
  E6 : tm q.E d.wall = some ⟨d.wall, .R, some q.H⟩
  F0 : tm q.F 0 = some ⟨3, .L, some q.G⟩
  F1 : tm q.F 1 = some ⟨4, .L, some q.G⟩
  F3 : tm q.F 3 = some ⟨3, .L, some q.G⟩
  F4 : tm q.F 4 = some ⟨d.x, .R, some q.F⟩
  F5 : tm q.F 5 = some ⟨d.y, .R, some q.F⟩

  G1 : tm q.G d.e = some ⟨3, .R, some q.H⟩
  G2 : tm q.G d.op = some ⟨4, .L, some q.G⟩
  G3 : tm q.G 3 = some ⟨d.e, .R, some q.C⟩
  G4 : tm q.G d.x = some ⟨4, .L, some q.G⟩
  G5 : tm q.G d.y = some ⟨5, .L, some q.G⟩
  G6 : tm q.G d.g = some ⟨d.op, .R, some q.H⟩
  H2 : tm q.H d.op = some ⟨0, .L, some q.E⟩
  H3 : tm q.H 3 = some ⟨1, .L, some q.H⟩
  H4 : tm q.H 4 = some ⟨d.g, .R, some q.F⟩
  H5 : tm q.H 5 = some ⟨d.e, .R, some q.C⟩

def wall (d : Dye) (l : T) := cons0 d.wall l
def frame (q : Label) (d : Dye) (l : T) (v : W) (k : Nat) := edge q (push d (wall d l) v) k
def start (q : Label) (d : Dye) (l : T) (v : W) (e k : Nat) := edge q (rep e 3 (d.op::push d (wall d l) v)) k
def terminal (q : Label) (d : Dye) (l : T) (k : Nat) := R q.H (wall d l) (0::rep (k+1) 1 [])

theorem pushNe {d : Dye} {l : T} (a : l≠[]) (v : W) : push d l v≠[] := by simp [push,a]

variable {tm : TM} {p q x y : Nat} {d : Dye}
theorem rrBack (a : tm p x = some ⟨y,.R,some q⟩) (l : T) (ne : l≠[]) (r : T) :
    Run tm (R p l (x::r)) (R q (y::l) r) := by
  have z := rr a l r
  cases l <;> cases y <;> first | contradiction | exact z

theorem east (nz : Bright d) (e4 : tm p 4 = some ⟨d.x,.R,some p⟩) (e5 : tm p 5 = some ⟨d.y,.R,some p⟩)
    (l : T) (v : W) (r : T) : Run tm (R p l (queue v r)) (R p (Shift.buf d.toDye l v) r) := by
  induction v generalizing l with
  | nil => exact stay _
  | cons b v ih =>
    rw [Shift.buf_cons]
    cases b
    · exact (rrN e5 nz.y l _).trans (ih _)
    · exact (rrN e4 nz.x l _).trans (ih _)
end BB.Cut.Mix
