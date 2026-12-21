import CutTables
namespace BB.Cut
open Dyck (Forest enc)
open Pairs (Run stay)
open Pairs.Instr (Stops stopOfRun)
open Compressed66 (score)

theorem sameCopy {v x y : W} {i : Nat} (a : Copied v i x) (b : Copied v i y) : x=y := by
  apply List.ext_getElem (a.1.trans b.1.symm)
  intro n g f
  have h := (a.2 n g).trans (b.2 n f).symm
  rw [List.getElem?_eq_getElem g,List.getElem?_eq_getElem f] at h
  exact Option.some.inj h

/- The count k in the word-level relation is one less than actual fuel. -/
inductive Next : W → Nat → W → Nat → Prop where
  | close (v : W) (k : Nat) : Next (v++[false]) k v (k+1)
  | root (p : Forest) (k : Nat) : Next (enc p++[true]) k (enc p) (k+1)
  | child (u : W) (n : Nat) (p : Forest) (k : Nat) {w : W} (c : Copied (periodOf n p) k w) :
      Next ((u++segment n p)++[true]) k (u++w) 0

inductive Path : W → Nat → Nat → Prop where
  | terminal (k : Nat) : Path [] k k
  | step {v w k j z} : Next v k w j → Path w j z → Path v k z

def frame (q : Label) (v : W) (k : Nat) := edge q (push [6] v) k
end BB.Cut
