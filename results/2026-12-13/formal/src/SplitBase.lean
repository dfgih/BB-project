import MixZero
namespace BB.Cut.Split
open Pairs (Run stay)
open Mix (rrBack)

structure Core (tm : TM) (q : Label) (x v : Nat) : Prop where
  C0 : tm q.C 0 = some ⟨4,.R,some q.F⟩
  C1 : tm q.C 1 = some ⟨2,.L,some x⟩
  C3 : tm q.C 3 = some ⟨3,.L,some x⟩
  C4 : tm q.C 4 = some ⟨1,.R,some q.C⟩
  C2 : tm q.C 2 = some ⟨4,.R,some q.C⟩
  E1 : tm q.E 1 = some ⟨2,.R,some q.C⟩
  E3 : tm q.E 3 = some ⟨1,.L,some q.E⟩
  Ev : tm q.E v = some ⟨v,.R,some q.H⟩
  F0 : tm q.F 0 = some ⟨3,.L,some q.G⟩
  F1 : tm q.F 1 = some ⟨4,.L,some q.G⟩
  F3 : tm q.F 3 = some ⟨3,.L,some q.G⟩
  F4 : tm q.F 4 = some ⟨1,.R,some q.F⟩
  F2 : tm q.F 2 = some ⟨4,.R,some q.F⟩
  G0 : tm q.G 0 = some ⟨1,.R,some q.H⟩
  G1 : tm q.G 1 = some ⟨4,.L,some q.G⟩
  G2 : tm q.G 2 = some ⟨4,.L,some q.G⟩
  G3 : tm q.G 3 = some ⟨3,.R,some q.C⟩
  G4 : tm q.G 4 = some ⟨2,.L,some q.G⟩
  H1 : tm q.H 1 = some ⟨0,.L,some q.E⟩
  H3 : tm q.H 3 = some ⟨1,.L,some q.H⟩
  H4 : tm q.H 4 = some ⟨0,.R,some q.F⟩
  H2 : tm q.H 2 = some ⟨3,.R,some q.C⟩
  X1 : tm x 1 = some ⟨4,.L,some x⟩
  X2 : tm x 2 = some ⟨4,.L,some q.E⟩
  X3 : tm x 3 = some ⟨3,.R,some q.H⟩
  X4 : tm x 4 = some ⟨2,.L,some x⟩

def ink (v : Nat) : Mix.Dye := ⟨⟨1,4,0,3,v⟩,1⟩
def op (b : Bool) := if b then 4 else 2
def paint (b : Bool) := if b then 1 else 4
def seq (v : W) (r : T) := v.map op ++ r
def temp (l : T) (v : W) := v.reverse.map paint ++ l
def hot (q : Label) (l : T) (v : W) (k : Nat) := R q.H l (seq v (rep k 1 []))
def tailQ (q : Label) (l : T) (v : W) (k : Nat) := R q.H l (seq v (3::rep k 1 []))
@[simp] theorem seq_app (v w : W) (r : T) : seq (v++w) r=seq v (seq w r) := by simp [seq,List.append_assoc]
@[simp] theorem seq_cons (b : Bool) (v : W) (r : T) : seq (b::v) r=op b::seq v r := rfl
@[simp] theorem seq_nil (r : T) : seq [] r=r := rfl
@[simp] theorem temp_cons (l : T) (b : Bool) (v : W) : temp l (b::v)=temp (paint b::l) v := by
  simp [temp,List.append_assoc]
theorem opRun (n : Nat) (r : T) : seq (List.replicate n true) r = rep n 4 r := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,rep,op,ih]

variable {tm : TM} {p : Nat}
theorem east (a : tm p 4=some ⟨1,.R,some p⟩) (b : tm p 2=some ⟨4,.R,some p⟩)
    (l : T) (v : W) (r : T) : Run tm (R p l (seq v r)) (R p (temp l v) r) := by
  induction v generalizing l with
  | nil => exact stay _
  | cons x v ih =>
    rw [temp_cons]
    cases x
    · exact (rr b l _).trans (ih _)
    · exact (rr a l _).trans (ih _)
theorem west (a : tm p 1=some ⟨4,.L,some p⟩) (b : tm p 4=some ⟨2,.L,some p⟩)
    (l : T) (v : W) (r : T) : Run tm (L p (temp l v) r) (L p l (seq v r)) := by
  induction v generalizing l with
  | nil => exact stay _
  | cons x v ih =>
    rw [temp_cons]
    cases x
    · exact (ih _).trans (ll b l _)
    · exact (ih _).trans (ll a l _)
end BB.Cut.Split
