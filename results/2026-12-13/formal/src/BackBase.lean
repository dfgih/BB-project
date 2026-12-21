import ShiftPath
/- Guard the zero close marker by the nonempty left context. -/
namespace BB.Cut.Back
open Pairs (Run stay)
open Shift (Core Dye rrN lrN grow0N west buf)

structure Bright (d : Dye) : Prop where
  x : d.x≠0
  y : d.y≠0
  g : d.g≠0
def wall (d : Dye) (l : T) := cons0 d.wall l
def frame (q : Label) (d : Dye) (l : T) (v : W) (k : Nat) := edge q (push (wall d l) v) k
def start (q : Label) (d : Dye) (l : T) (v : W) (e k : Nat) := edge q (rep e 3 (2::push (wall d l) v)) k
def terminal (q : Label) (d : Dye) (l : T) (k : Nat) := R q.H (wall d l) (0::rep (k+1) 1 [])

theorem pushNe {l : T} (a : l≠[]) (v : W) : push l v≠[] := by simp [push,a]

variable {tm : TM} {p q x y : Nat} {d : Dye}
theorem rrBack (a : tm p x = some ⟨y,.R,some q⟩) (l : T) (ne : l≠[]) (r : T) :
    Run tm (R p l (x::r)) (R q (y::l) r) := by
  have z := rr a l r
  cases l <;> cases y <;> first | contradiction | exact z

theorem east (nz : Bright d) (e4 : tm p 4 = some ⟨d.x,.R,some p⟩) (e5 : tm p 5 = some ⟨d.y,.R,some p⟩)
    (l : T) (v : W) (r : T) : Run tm (R p l (queue v r)) (R p (Shift.buf d l v) r) := by
  induction v generalizing l with
  | nil => exact stay _
  | cons b v ih =>
    rw [Shift.buf_cons]
    cases b
    · exact (rrN e5 nz.y l _).trans (ih _)
    · exact (rrN e4 nz.x l _).trans (ih _)
end BB.Cut.Back
