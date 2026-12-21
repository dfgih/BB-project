import CutRound
namespace BB.Cut
open Pairs (Run)
open Dyck (enc Forest node DyckPrefix cut)

theorem opensOrLast (v : W) :
    (∃ n, v=List.replicate n true) ∨ (∃ u : W, ∃ n, v=(u++[false])++List.replicate n true) := by
  induction v with
  | nil => exact .inl ⟨0,rfl⟩
  | cons b v ih =>
    rcases ih with ⟨n,rfl⟩|⟨u,n,rfl⟩
    · cases b
      · exact .inr ⟨[],n,rfl⟩
      · exact .inl ⟨n+1,(List.replicate_succ true n).symm⟩
    · exact .inr ⟨b::u,n,rfl⟩

theorem starts (p : Forest) : enc p=[] ∨ ∃ r,enc p=true::r := by
  induction p with
  | nil => exact .inl rfl
  | snoc _ c ih _ =>
    rw [enc]
    rcases ih with e|⟨r,e⟩
    · rw [e]; exact .inr ⟨_,rfl⟩
    · rw [e]; exact .inr ⟨_,rfl⟩

theorem opensAdd (n : Nat) (v : W) :
    List.replicate n true ++ (true::v) = List.replicate (n+1) true ++ v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons true) ih

def Legal (v : W) := DyckPrefix (v++[true]) ∧ (v=[] ∨ ∃ r, v=true::false::r)
theorem partition {v : W} (p : Legal v) :
    (∃ c, v=enc c) ∨ (∃ u n c, v=u++segment n c) := by
  obtain ⟨⟨f,g⟩,s⟩ := p
  rcases cut g with ⟨c,e,_⟩|⟨l,c,rfl,_⟩
  · exact .inl ⟨c,e⟩
  rcases opensOrLast l with ⟨n,rfl⟩|⟨u,n,rfl⟩
  · cases n with
    | zero =>
      rcases starts c with e|⟨r,e⟩ <;> simp [e] at s
    | succ n =>
      rw [List.replicate_succ,List.cons_append,opensAdd,List.replicate_succ] at s
      simp at s
  · refine .inr ⟨u,n,c,?_⟩
    rw [List.append_assoc,opensAdd,List.append_assoc]
    rfl

def Outcome (tm : TM) (q : Label) (v : W) (e k : Nat) :=
    ((∃ p, v=enc p) ∧ Run tm (start q v e k) (edge q (push [6] v) (k+e+1))) ∨
    ∃ u n p w, v=u++segment n p ∧ Copied (periodOf n p) (k+e) w ∧
      1≤k+e+extra (periodOf n p) (k+e) ∧
      (u++w).length+1=v.length+1+(k+e+1)+1+extra (periodOf n p) (k+e) ∧
      Run tm (start q v e k) (edge q (push [6] (u++w)) 0)

theorem round {tm : TM} {q : Label} (h : Core tm q) {v : W} (s : Legal v) (e k : Nat) :
    Outcome tm q v e k := by
  rcases partition s with ⟨p,rfl⟩|⟨u,n,p,rfl⟩
  · exact .inl ⟨⟨p,rfl⟩,balanced h p e k⟩
  obtain ⟨w,b,r⟩ := positive h u n p e k
  refine .inr ⟨u,n,p,w,rfl,b,?_,?_,r⟩
  · cases k+e with
    | zero => exact Nat.le_refl 1
    | succ i => omega
  · have z := b.1
    have d : (periodOf n p).length=(segment n p).length+2 := by simp [periodOf]
    rw [List.length_append,List.length_append]
    omega

end BB.Cut
