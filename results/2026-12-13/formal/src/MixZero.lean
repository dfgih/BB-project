import MixPath
namespace BB.Cut.Mix

/- Only the far left is normalized. This lets a proof with an explicit zero
   sentinel describe the same execution on the canonical two-sided tape. -/
def stripZeros : T → T
  | [] => []
  | x::xs => cons0 x (stripZeros xs)
def norm (c : Config) := {c with left:=stripZeros c.left}

theorem normWrite (x : Nat) (xs : T) :
    stripZeros (cons0 x xs) = cons0 x (stripZeros xs) := by
  cases x <;> cases xs <;> rfl

theorem normStep (tm : TM) (c : Config) :
    (step tm c).map norm=step tm (norm c) := by
  cases c with
  | mk q l x r =>
    cases q with
    | none => rfl
    | some q =>
      simp only [step,norm]
      cases tm q x with
      | none => rfl
      | some a =>
        cases a with
        | mk y m q =>
          cases m with
          | R => cases r <;> simp [norm,normWrite]
          | L =>
            cases l with
            | nil => rfl
            | cons z t =>
              simp only [stripZeros,Option.map,norm]
              cases stripZeros t <;> cases z <;> rfl

theorem normSteps (tm : TM) (n : Nat) (c : Config) :
    (steps tm n c).map norm=steps tm n (norm c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [steps,steps,←normStep]
    cases step tm c with
    | none => rfl
    | some a => exact ih a

theorem stripPush {d : Dye} (b : Bright d) (v : W) (l : T) :
    stripZeros (push d l v)=push d (stripZeros l) v := by
  induction v generalizing l with
  | nil => rfl
  | cons x v ih =>
    rw [push_cons,push_cons,ih,stripZeros]
    rw [Shift.brightCons (show raw d x≠0 by cases x <;> simp [raw,b.op])]

theorem normL (p : Nat) (l r : T) :
    norm (L p l r)=L p (stripZeros l) r := by
  cases l with
  | nil => rfl
  | cons x t =>
    simp only [L,Pairs.left,norm,stripZeros]
    cases stripZeros t <;> cases x <;> rfl

theorem unguarded {tm : TM} {q : Label} {d : Dye} (h : Core tm q d) (b : Bright d)
    (ctx : T) {v k z} (p : Path v k z) (g : One.Starts v) :
    ∃ j,z=j+1 ∧ Pairs.Run tm (frame q d ctx v k) (terminal q d ctx j) := by
  by_cases a : wall d ctx≠[]
  · exact stepsPath h b a p g
  have empty : wall d ctx=[] := by simpa using a
  obtain ⟨j,e,n,r⟩ := stepsPath h b (l:=[0]) (by simp [wall,cons0_cons]) p g
  have u : stripZeros (wall d [0])=wall d ctx := by
    unfold wall at empty ⊢
    cases e : d.wall <;> rw [e] at empty <;> cases ctx <;> first | contradiction | rfl
  refine ⟨j,e,n,?_⟩
  have s := (normSteps tm n (frame q d [0] v k)).symm.trans (congrArg (Option.map norm) r)
  unfold frame edge at s ⊢
  rw [normL,stripPush b,u] at s
  simpa only [Option.map,norm,terminal,R,Pairs.right,mkCfgR,u] using s

end BB.Cut.Mix
