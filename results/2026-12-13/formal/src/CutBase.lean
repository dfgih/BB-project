import Instr
/- Single-close variant of maxilism NO-S1 (CC BY 4.0), hzyhhzy forest and
   S57. Adapted here for weighted forest paths. -/
namespace BB.Cut
open Pairs (Run stay)
abbrev L := Pairs.left
abbrev R := Pairs.right
abbrev W := List Bool
abbrev T := List Nat
structure Label where
  C : Nat
  E : Nat
  F : Nat
  G : Nat
  H : Nat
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
  E6 : tm q.E 6 = some ⟨0, .R, some q.F⟩
  F0 : tm q.F 0 = some ⟨3, .L, some q.G⟩
  F1 : tm q.F 1 = some ⟨4, .L, some q.G⟩
  F3 : tm q.F 3 = some ⟨3, .L, some q.G⟩
  F4 : tm q.F 4 = some ⟨4, .R, some q.F⟩
  F5 : tm q.F 5 = some ⟨5, .R, some q.F⟩
  G0 : tm q.G 0 = some ⟨6, .R, some q.H⟩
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

variable {tm : TM} {p q x y : Nat}
theorem rr (a : tm p x = some ⟨y,.R,some q⟩) (l r : T) :
    Run tm (R p l (x::r)) (R q (cons0 y l) r) := by
  refine ⟨1,?_⟩
  cases r <;> simp [Reaches,steps,step,R,Pairs.right,mkCfgR,a]
theorem rl (a : tm p x = some ⟨y,.L,some q⟩) (l r : T) :
    Run tm (R p l (x::r)) (L q l (cons0 y r)) := by
  refine ⟨1,?_⟩
  cases l <;> simp [Reaches,steps,step,R,Pairs.right,mkCfgR,L,Pairs.left,a]
theorem ll (a : tm p x = some ⟨y,.L,some q⟩) (l r : T) :
    Run tm (L p (x::l) r) (L q l (cons0 y r)) := by
  refine ⟨1,?_⟩
  cases l <;> simp [Reaches,steps,step,L,Pairs.left,a]
theorem lr (a : tm p x = some ⟨y,.R,some q⟩) (l r : T) :
    Run tm (L p (x::l) r) (R q (cons0 y l) r) := by
  refine ⟨1,?_⟩
  cases r <;> simp [Reaches,steps,step,R,Pairs.right,mkCfgR,L,Pairs.left,a]
theorem turn0 (a : tm p 0 = some ⟨y,.L,some q⟩) (l : T) :
    Run tm (R p l []) (L q l (cons0 y [])) := by
  refine ⟨1,?_⟩
  cases l <;> simp [Reaches,steps,step,R,Pairs.right,mkCfgR,L,Pairs.left,a]
theorem grow0 (a : tm p 0 = some ⟨y,.R,some q⟩) (l : T) :
    Run tm (R p l []) (R q (cons0 y l) []) := by
  refine ⟨1,?_⟩
  simp [Reaches,steps,step,R,Pairs.right,mkCfgR,a]

def raw (x : Bool) : Nat := if x then 2 else 3
def mark (x : Bool) : Nat := if x then 4 else 5
def push (l : T) (v : W) := v.reverse.map raw ++ l
def buf (l : T) (v : W) := v.reverse.map mark ++ l
def queue (v : W) (r : T) := v.map mark ++ r
@[simp] theorem push_app (l : T) (v w : W) : push l (v++w) = push (push l v) w := by
  simp [push,List.reverse_append,List.append_assoc]
@[simp] theorem buf_app (l : T) (v w : W) : buf l (v++w) = buf (buf l v) w := by
  simp [buf,List.reverse_append,List.append_assoc]
@[simp] theorem queue_app (v w : W) (r : T) : queue (v++w) r = queue v (queue w r) := by
  simp [queue,List.append_assoc]
@[simp] theorem push_cons (l : T) (x : Bool) (v : W) : push l (x::v) = push (raw x::l) v := by
  simp [push,List.append_assoc]
@[simp] theorem buf_cons (l : T) (x : Bool) (v : W) : buf l (x::v) = buf (mark x::l) v := by
  simp [buf,List.append_assoc]
@[simp] theorem queue_cons (x : Bool) (v : W) (r : T) : queue (x::v) r = mark x::queue v r := rfl
@[simp] theorem push_nil (l : T) : push l [] = l := rfl
@[simp] theorem buf_nil (l : T) : buf l [] = l := rfl
@[simp] theorem queue_nil (r : T) : queue [] r = r := rfl

theorem east (e4 : tm p 4 = some ⟨4,.R,some p⟩) (e5 : tm p 5 = some ⟨5,.R,some p⟩)
    (l : T) (v : W) (r : T) : Run tm (R p l (queue v r)) (R p (buf l v) r) := by
  induction v generalizing l with
  | nil => exact stay _
  | cons b v ih =>
    rw [buf_cons]
    cases b
    · exact (rr e5 l _).trans (ih _)
    · exact (rr e4 l _).trans (ih _)
theorem west (e4 : tm p 4 = some ⟨4,.L,some p⟩) (e5 : tm p 5 = some ⟨5,.L,some p⟩)
    (l : T) (v : W) (r : T) : Run tm (L p (buf l v) r) (L p l (queue v r)) := by
  induction v generalizing l with
  | nil => exact stay _
  | cons b v ih =>
    rw [buf_cons]
    cases b
    · exact (ih _).trans (ll e5 l _)
    · exact (ih _).trans (ll e4 l _)

end BB.Cut
