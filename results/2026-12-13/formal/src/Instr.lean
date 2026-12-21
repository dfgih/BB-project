import Pairs

namespace BB.Pairs.Instr
open Compressed66

def total (xs : List Nat) : Nat := xs.foldr Nat.add 0
theorem small5 (x : Nat) (h : x<5) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 := by omega
/-- A missing instruction supplies no physical step. -/
def paid (tm : TM) (c : Config) : Option Config := do
  let q ← c.st
  let _ ← tm q c.cur
  step tm c

def paidSteps (tm : TM) : Nat → Config → Option Config
  | 0,c => some c
  | n+1,c => (paid tm c).bind (paidSteps tm n)

def Stops (tm : TM) (t : Nat) (d : Config) : Prop :=
  paidSteps tm t initConfig = some d ∧ d.st ≠ none ∧ paid tm d = none

variable {tm : TM} {c d : Config} {t : Nat}
theorem alive (run : Reaches tm c d t) (hd : d.st ≠ none) : c.st ≠ none := by
  intro h
  cases t with
  | zero => change some c = some d at run; cases run; exact hd h
  | succ n => simp [Reaches,steps,step,h] at run

theorem transfer {other : TM}
    (ext : ∀ q x a, tm q x = some a → other q x = some a)
    (run : Reaches tm c d t) (hd : d.st ≠ none) :
    paidSteps tm t c = some d ∧ Reaches other c d t := by
  induction t generalizing c with
  | zero => exact ⟨run,run⟩
  | succ t ih =>
    obtain ⟨q,hq⟩ : ∃ q, c.st = some q := by
      cases eq : c.st with
      | none => exact False.elim (alive run hd eq)
      | some q => exact ⟨q,rfl⟩
    cases h : step tm c with
    | none => simp [Reaches,steps,h] at run
    | some e =>
      have rem : Reaches tm e d t := by simpa only [Reaches,steps,h] using run
      have he := alive rem hd
      cases op : tm q c.cur with
      | none => simp [step,hq,op] at h; cases h; exact False.elim (he rfl)
      | some a =>
        have ps : paid tm c = some e := by simp [paid,hq,op,h]
        have st : step other c = some e := by
          simpa only [step,hq,ext q c.cur a op,op] using h
        have tail := ih rem
        exact ⟨by simpa [paidSteps,ps] using tail.1,steps_succ other t c e d st tail.2⟩

theorem stopOfRun (run : Reaches tm initConfig d t) (hd : d.st ≠ none) (hp : paid tm d = none) :
    Stops tm t d ∧ score d ≤ t :=
  ⟨⟨(transfer (other:=tm) (fun _ _ _ e => e) run hd).1,hd,hp⟩,blankScoreLeTime run⟩

end BB.Pairs.Instr
