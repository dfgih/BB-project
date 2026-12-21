import CrossZ
namespace BB.Cross
open Pairs (Run backward)
open Compressed66
def F (p : Nat) := iter Z (p+2) 5
def a := iter Z 2 5
def m := F a
def v := Z 14
def V := iter F (m-1) v
def final (p : Nat) := mkCfgR none (1::rep (p+1) 2 []) []

theorem boot : Reaches machine initConfig (Y 5 [3,3,2]) 34 := by rfl
theorem seed (u : Word) : Reaches machine (L D [] (3::u)) (Y 5 (3::u)) 26 := by rfl
theorem send (p : Nat) (u : Word) : Run machine (Y p (2::u)) (Y (F p) u) := by
  have e : machine D 2 = some ⟨3,Dir.L,some D⟩ := rfl
  have g := backward e (p+2) [] u
  have b : Run machine (Y p (2::u)) (L D (rep (p+2) 2 []) u) := ⟨1,rfl⟩
  exact ((b.trans g).trans ⟨26,seed _⟩).trans (batch core (p+2) 5 u)
theorem series (n p : Nat) (u : Word) :
    Run machine (Y p (rep n 2 u)) (Y (iter F n p) u) := by
  induction n generalizing p with
  | zero => exact Pairs.stay _
  | succ n ih =>
    rw [iter_add]
    exact (send p (rep n 2 u)).trans (ih _)

theorem stamps (p : Nat) (u : Word) :
    Run machine (L C (rep p 2 []) (4::u)) (L C [] (4::rep p 2 u)) := by
  induction p generalizing u with
  | zero => exact Pairs.stay _
  | succ p ih =>
    have a := ih (2::u)
    rw [rep_snoc_one] at a
    refine Run.trans ?_ a
    cases p <;> exact ⟨3,rfl⟩
theorem prepare (p : Nat) : Run machine (Y (p+1) []) (Y 14 (3::rep p 2 [1])) := by
  have d : Run machine (Y (p+1) []) (L C (rep (p+1) 2 []) [4,1]) := ⟨5,rfl⟩
  have a := d.trans (stamps (p+1) [1])
  have b : Run machine (L C [] (4::rep (p+1) 2 [1])) (X 2 1 (3::3::rep p 2 [1])) := ⟨19,rfl⟩
  exact (a.trans b).trans (descend core 2 1 (3::rep p 2 [1]))

theorem positive (p : Nat) : 1≤Z p := by
  have g (k x : Nat) : 1≤G k x := by
    induction k generalizing x with
    | zero => exact Nat.le_trans (show 1≤3 by decide) (Nat.le_add_left _ _)
    | succ k ih => exact ih _
  exact g p 2
theorem nonzero (p : Nat) : 1≤F p := positive _
theorem middle (p : Nat) (h : 1≤p) : Run machine (Y p []) (Y (iter F (p-1) v) [1]) := by
  obtain ⟨s,rfl⟩ : ∃ s,p=s+1 := ⟨_,(Nat.sub_add_cancel h).symm⟩
  exact ((prepare s).trans (one core 14 _)).trans (series s v [1])
theorem first : Run machine initConfig (Y m []) :=
  ((Run.trans ⟨34,boot⟩ (batch core 2 5 [2])).trans (send a []))
theorem endStep (p : Nat) : Reaches machine (Y p [1]) (final p) 2 := by rfl
theorem reach : Run machine initConfig (final V) :=
  (first.trans (middle m (nonzero a))).trans ⟨2,endStep _⟩
theorem points (p : Nat) : score (final p)=p+2 := by
  change 1+count (rep (p+1) 2 [])+0+0=p+2
  rw [countRep (s:=2) (by decide)]
  simp [count]; omega
theorem stops : ∃ t,Reaches machine initConfig (final V) t ∧ HaltsIn machine initConfig t ∧
    score (final V)=V+2 ∧ V+2≤t := by
  obtain ⟨t,r⟩ := reach
  exact ⟨t,r,⟨_,r,rfl⟩,points _,Nat.le_trans (Nat.le_of_eq (points V).symm) (blankScoreLeTime r)⟩

end BB.Cross
