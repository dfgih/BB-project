import CutQueue
namespace BB.Cut
open Pairs (Run stay)
def extra (v : W) (i : Nat) := if v[i % v.length]? = some false then 1 else 0
def Copied (v : W) (i : Nat) (w : W) := w.length = v.length + i + extra v i ∧
  ∀ n, n<w.length → w[n]? = v[n % v.length]?

theorem period {a v b : W} (e : v++a=a++b) (h : 0<v.length) (i : Nat)
    (s : i<(v++a).length) : (v++a)[i]?=v[i%v.length]? := by
  induction i using Nat.strongInductionOn with
  | ind i ih =>
    by_cases g : i<v.length
    · rw [List.getElem?_append g,Nat.mod_eq_of_lt g]
    have d : v.length≤i := Nat.le_of_not_gt g
    have z : i-v.length<a.length := by simp at s;omega
    rw [List.getElem?_append_right d,← List.getElem?_append (l₂:=b) z,← e,Nat.mod_eq_sub_mod d]
    exact ih _ (by omega) (by omega)

theorem produced {a v b : W} {x : Bool} (e : v++a=a++(x::b)) (h : 0<v.length) :
    v[a.length%v.length]?=some x := by
  rw [← period e h a.length (by simp;omega),e,List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem copyOpen {a v b : W} (e : v++a=a++(true::b)) (h : 0<v.length) :
    Copied v a.length (a++(true::b)) := by
  have g := produced e h
  rw [← e]
  exact ⟨by simp [extra,g],period e h⟩

theorem copyClose {a v b : W} (e : v++a=a++(false::b)) (h : 0<v.length) :
    Copied v a.length (a++(false::(b++[false]))) := by
  have g := produced e h
  have u : v++(a++[false])=(a++[false])++(b++[false]) := by
    rw [←List.append_assoc,e]
    simp [List.append_assoc]
  rw [show a++(false::(b++[false]))=v++(a++[false]) by rw [u];simp]
  exact ⟨by simp [extra,g,Nat.add_assoc],period u h⟩

variable {tm : TM} {q : Label} (h : Core tm q)
include h
theorem advanceMany (l : T) (v : W) (k : Nat) (ne : v≠[]) :
    ∃ a w : W, a.length=k ∧ w≠[] ∧ v++a=a++w ∧
      Run tm (live q l v k) (live q (push l a) w 0) := by
  induction k generalizing l v with
  | zero => exact ⟨[],v,rfl,ne,by simp,stay _⟩
  | succ k ih =>
    cases v with
    | nil => contradiction
    | cons x v =>
      obtain ⟨a,w,p,n,e,t⟩ := ih (raw x::l) (v++[x]) (by simp)
      refine ⟨x::a,w,by simp [p],n,?_,?_⟩
      · simpa [List.append_assoc] using congrArg (List.cons x) e
      rw [push_cons]
      exact (advance h l v k x).trans t

theorem truncate (l : T) (v : W) (i : Nat) (ne : v≠[]) :
    ∃ w : W, Copied v i w ∧ Run tm (live q l v i) (edge q (push l w) 0) := by
  obtain ⟨a,z,rfl,n,e,r⟩ := advanceMany h l v i ne
  have hv : 0<v.length := by cases v <;> simp_all
  cases z with
  | nil => contradiction
  | cons x b =>
    cases x
    · refine ⟨_,copyClose e hv,?_⟩
      rw [push_app,push_cons]
      exact (r.trans (unpaidClose h _ b)).trans (drain h _ _ 0)
    · refine ⟨_,copyOpen e hv,?_⟩
      rw [push_app,push_cons]
      exact (r.trans (unpaidOpen h _ b)).trans (drain h _ _ 0)

end BB.Cut
