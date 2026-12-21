import OnePath
/- Parametric right and left sweep colours for director's 26-slot hot core.
   Field names refer to the unshifted logical reads. -/
namespace BB.Cut.Shift
open Pairs (Run stay)
structure Dye where
  x : Nat
  y : Nat
  g : Nat
  e : Nat
  wall : Nat
structure Bright (d : Dye) : Prop where
  x : d.x≠0
  y : d.y≠0
  g : d.g≠0
  e : d.e≠0

def wall (d : Dye) := cons0 d.wall []
def frame (q : Label) (d : Dye) (v : W) (k : Nat) := edge q (push (wall d) v) k
def start (q : Label) (d : Dye) (v : W) (e k : Nat) := edge q (rep e 3 (2::push (wall d) v)) k
def terminal (q : Label) (d : Dye) (k : Nat) := R q.H (wall d) (0::rep (k+1) 1 [])

structure Core (tm : TM) (q : Label) (d : Dye) : Prop where
  C0 : tm q.C 0 = some ⟨d.y, .R, some q.F⟩
  C1 : tm q.C 1 = some ⟨5, .L, some q.E⟩
  C3 : tm q.C 3 = some ⟨3, .L, some q.E⟩
  C4 : tm q.C 4 = some ⟨d.x, .R, some q.C⟩
  C5 : tm q.C 5 = some ⟨d.y, .R, some q.C⟩
  E1 : tm q.E d.e = some ⟨3, .R, some q.H⟩
  E2 : tm q.E 2 = some ⟨d.x, .R, some q.C⟩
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
  G2 : tm q.G 2 = some ⟨4, .L, some q.G⟩
  G3 : tm q.G 3 = some ⟨d.e, .R, some q.C⟩
  G4 : tm q.G d.x = some ⟨4, .L, some q.G⟩
  G5 : tm q.G d.y = some ⟨5, .L, some q.G⟩
  G6 : tm q.G d.g = some ⟨2, .R, some q.H⟩
  H2 : tm q.H 2 = some ⟨0, .L, some q.E⟩
  H3 : tm q.H 3 = some ⟨1, .L, some q.H⟩
  H4 : tm q.H 4 = some ⟨d.g, .R, some q.F⟩
  H5 : tm q.H 5 = some ⟨d.e, .R, some q.C⟩

variable {tm : TM} {p q x y : Nat} {d : Dye}
theorem brightCons (h : y≠0) (l : T) : cons0 y l = y::l := by
  cases y <;> first | contradiction | rfl
theorem rrN (a : tm p x = some ⟨y,.R,some q⟩) (h : y≠0) (l r : T) :
    Run tm (R p l (x::r)) (R q (y::l) r)  := by
  have z := rr a l r
  rwa [brightCons h] at z
theorem lrN (a : tm p x = some ⟨y,.R,some q⟩) (h : y≠0) (l r : T) :
    Run tm (L p (x::l) r) (R q (y::l) r)  := by
  have z := lr a l r
  rwa [brightCons h] at z
theorem grow0N (a : tm p 0 = some ⟨y,.R,some q⟩) (h : y≠0) (l : T) :
    Run tm (R p l []) (R q (y::l) [])  := by
  have z := grow0 a l
  rwa [brightCons h] at z

def markL (d : Dye) (b : Bool) := if b then d.x else d.y
def buf (d : Dye) (l : T) (v : W) := v.reverse.map (markL d) ++ l
@[simp] theorem buf_cons (d : Dye) (l : T) (x : Bool) (v : W) :
    buf d l (x::v) = buf d (markL d x::l) v := by simp [buf,List.append_assoc]

theorem east (nz : Bright d) (e4 : tm p 4 = some ⟨d.x,.R,some p⟩) (e5 : tm p 5 = some ⟨d.y,.R,some p⟩)
    (l : T) (v : W) (r : T) : Run tm (R p l (queue v r)) (R p (buf d l v) r) := by
  induction v generalizing l with
  | nil => exact stay _
  | cons b v ih =>
    rw [buf_cons]
    cases b
    · exact (rrN e5 nz.y l _).trans (ih _)
    · exact (rrN e4 nz.x l _).trans (ih _)
theorem west (e4 : tm p d.x = some ⟨4,.L,some p⟩) (e5 : tm p d.y = some ⟨5,.L,some p⟩)
    (l : T) (v : W) (r : T) : Run tm (L p (buf d l v) r) (L p l (queue v r)) := by
  induction v generalizing l with
  | nil => exact stay _
  | cons b v ih =>
    rw [buf_cons]
    cases b
    · exact (ih _).trans (ll e5 l _)
    · exact (ih _).trans (ll e4 l _)

end BB.Cut.Shift
