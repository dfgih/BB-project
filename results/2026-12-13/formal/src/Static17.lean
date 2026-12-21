import Tables17
namespace BB.Seventeen
open Pairs (Run)
open Pairs.Instr (Stops stopOfRun paid)
open Compressed66

def U19 := iter (Y 0) 2 0
def K19 := 2*U19+1
def V19 := fall Y (2*U19+1) 1

def M := fall P 4 0
theorem cold19 (m : Nat) :
    Reaches t19 (X 1 0 m []) (L A (2::stack 1 m) [4,1,1]) 7 := by rfl
theorem arc19 (m : Nat) : Run t19 (X 1 0 m []) (endD (fall Y (2*m+1) 1) [1,1]) := by
  have e : Run t19 (X 1 0 m []) (L A (2::stack 1 m) [4,1,1]) := ⟨_,cold19 m⟩
  have p := swing core19 m 0 [1,1]
  rw [Nat.add_zero] at p
  exact (e.trans p).trans (finish core19 _ _ _)

theorem run19 : Run t19 (X 1 0 0 [1,1]) (endD V19 [1,1]) := by
  have d := calls (yCall core19 0) 0 2 []
  rw [show iter (Y 0) 2 0=U19 from rfl] at d
  unfold V19
  exact d.trans (arc19 U19)

def Result (tm : TM) (v : Nat) (u : Word) :=
  ∃ t,Stops tm t (endD v u) ∧ score (endD v u) = 2*v+4+count u ∧ 2*v+4+count u≤t

theorem conclude {tm c m v u} (b : Reaches tm initConfig c m) (a : Run tm c (endD v u))
    (d : tm D 4=none) : Result tm v u := by
  obtain ⟨n,g⟩ := a
  have p : paid tm (endD v u)=none := by simp [paid,endD,R,Pairs.right,mkCfgR,d]
  obtain ⟨z,e⟩ := stopOfRun (reaches_trans b g) (by exact nofun) p
  have q : score (endD v u) = 2*v+4+count u := by
    change count (rep (2*v+2) 3 [2])+1+count u=_
    rw [countRep (by decide : 3≠0)]
    simp [count]
  exact ⟨_,z,q,Nat.le_trans (Nat.le_of_eq q.symm) e⟩

theorem accepted19 : Budget t19 5 19 ∧ Result t19 V19 [1,1] :=
  ⟨budget19,conclude start19 run19 rfl⟩
end BB.Seventeen
