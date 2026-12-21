import Q22End
namespace BB.TwentyTwo.Third
open Pairs (Run east west forward backward stay)
abbrev F := 5

structure More (tm : TM)  : Prop where
  toCore : Core tm
  A0 : tm A 0 = some ⟨2,.R,some C⟩
  D1 : tm D 1 = some ⟨2,.L,some F⟩
  E0 : tm E 0 = some ⟨1,.L,some D⟩
  E3 : tm E 3 = some ⟨3,.R,some E⟩
  F0 : tm F 0 = some ⟨3,.L,some B⟩
  F1 : tm F 1 = some ⟨4,.L,some F⟩

def Z : Nat → Nat → Nat
  | 0,x => fall Y (x+1) 3 + 2
  | k+1,x => iter (Z k) (x+1) 5
def endF (m : Nat) (u : Word) := R F [] (3::rep (m+2) 4 (2::u))
variable {tm : TM} (h : More tm)
include h

theorem exitD (m : Nat) (u : Word) :
    Run tm (endD m u) (X 2 0 (m+2) u) := by
  have a := (west h.D1 (rep (m+2) 1 []) u).trans (backward h.F1 (m+2) [] (2::u))
  have b := (west h.F0 [] (rep (m+2) 4 (2::u))).trans (east h.toCore.B0 [] (3::rep (m+2) 4 (2::u)))
  have c := (east h.E3 [3] (rep (m+2) 4 (2::u))).trans (forward h.toCore.E4 (m+2) [3,3] (2::u))
  exact (a.trans b).trans (c.trans (east h.toCore.E2 _ _))

theorem rise (k m : Nat) (u : Word) :
    Run tm (X 1 k m (1::u)) (X 2 0 (fall Y k m + 2) u) :=
  (finish h.toCore k m u).trans (exitD h _ _)

theorem high2 : Reset tm 2 := by
  intro k u
  have a := (east h.toCore.C3 [3] (2::rep k 2 u)).trans (west h.toCore.D2 [1,3] _)
  have b := (a.trans (west h.toCore.C1 [3] _)).trans (high h.toCore 0 (1::rep k 2 u))
  have c := columns h.toCore 2 0 5 k u
  rw [Nat.zero_add] at c
  exact (b.trans (rise h 0 3 _)).trans c

theorem zeroZ : Call tm 2 0 (Z 0) := by
  intro m u
  have a := (east h.toCore.C3 [3] (rep (m+1) 4 (2::u))).trans (forward h.toCore.D4 (m+1) [1,3] (2::u))
  rw [rep_snoc_one] at a
  have b := (a.trans (west h.toCore.D2 _ u)).trans (backward h.toCore.C1 (m+2) [3] (1::u))
  have c := b.trans (high h.toCore (m+1) (1::u))
  exact (prep0 h.toCore 2 0 m u).trans (c.trans (rise h (m+1) 3 _))

theorem finishZ (m : Nat) (u : Word) :
    Run tm (X 2 0 m (1::u)) (endF m u) := by
  have a := (east h.toCore.C3 [3] (rep (m+1) 4 (1::u))).trans (forward h.toCore.D4 (m+1) [1,3] (1::u))
  rw [rep_snoc_one] at a
  have b := (a.trans (west h.D1 _ u)).trans (backward h.F1 (m+2) [3] (2::u))
  exact (prep3 h.toCore 2 0 m u).trans b

theorem last (k m : Nat) (u : Word) :
    Run tm (X 2 k m (1::u)) (endF (fall Z k m) u) :=
  (descend h.toCore Z (r:=2) (high2 h) (fun _ _ => rfl) (zeroZ h) k m u).trans (finishZ h _ _)

end BB.TwentyTwo.Third
