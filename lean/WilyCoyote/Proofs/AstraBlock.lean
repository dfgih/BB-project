import WilyCoyote.Proofs.AstraIncoming
/-!
# Ported from GPT-6.3 Astra, "Wily Coyote: an explicit window for the first signal"
(busy-beaver-results-2026-12-13, auxiliary/wily/Block.lean). Unchanged except for
import paths, removed `#print axioms` lines and `Nat.strongRecOn` for Lean 4.36.
-/
namespace WilyCoyote.Review
open Sym Targets

def Kind (f : Sym → Sym) : Prop :=
  (f s0 = f s1 ∧ f s1 = f s2) ∨
  (f s1 = s1 ∧ f s2 = s2) ∨ (f s1 = s2 ∧ f s2 = s1)

theorem kindCell (s : Signal) : Kind (fun v => (cellStep v s).1) := by
  cases s with
  | arrive k =>
    match k with
    | 0 | 1 | 2 | k+3 => first | exact Or.inr (Or.inl ⟨rfl,rfl⟩) | exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  | make k =>
    match k with
    | 0 | 1 | 2 | 3 | k+4 => exact Or.inl ⟨rfl,rfl⟩
  | _ => first | exact Or.inr (Or.inl ⟨rfl,rfl⟩) | exact Or.inr (Or.inr ⟨rfl,rfl⟩)

theorem compose {f g : Sym → Sym} (hf : Kind f) (hg : Kind g) :
    Kind (fun x => g (f x)) := by
  rcases hg with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · have q : ∀ v, g v = g s2 := by intro v; cases v <;> simp [a,b]
    exact Or.inl ⟨(q _).trans (q _).symm,(q _).trans (q _).symm⟩
  all_goals
    rcases hf with ⟨u,v⟩ | ⟨u,v⟩ | ⟨u,v⟩ <;> simp [Kind,u,v,a,b]

theorem triple {f : Sym → Sym} (hf : Kind f) (v : Sym) : f (f (f v)) = f v := by
  rcases hf with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · have q : ∀ v, f v = f s2 := by intro u; cases u <;> simp [a,b]
    exact (q _).trans (q _).symm
  all_goals cases v <;> cases h : f s0 <;> simp [a,b,h]

def phase (s : Nat → Signal) (n : Nat) : Nat → Sym → Sym
 | 0, v => v
 | i+1, v => (cellStep (phase s n i v) (s (n+i))).1

theorem phaseKind (s : Nat → Signal) (n i : Nat) : Kind (phase s n i) := by
  induction i with
  | zero => exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  | succ i ih => exact compose (f:=phase s n i) (g:=fun v => (cellStep v (s (n+i))).1) ih (kindCell (s (n+i)))

theorem phaseVal (s : Nat → Signal) (n i : Nat) :
    cellVal s (n+i) = phase s n i (cellVal s n) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [←Nat.add_assoc, cellVal, phase, ih]

theorem phasePeriodic {s : Nat → Signal} {p t : Nat}
    (h : ∀ n, t ≤ n → s (n+p) = s n) (n : Nat) (hn : t ≤ n) (i : Nat) :
    phase s (n+p) i = phase s n i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext v
    rw [phase,phase,ih,show n+p+i = n+i+p by omega,h _ (by omega)]

theorem valueDouble {s : Nat → Signal} {p t : Nat}
    (h : ∀ n, t ≤ n → s (n+p) = s n) (n : Nat) (hn : t+p ≤ n) :
    cellVal s (n+p+p) = cellVal s n := by
  have aux (a : Nat) (ha : t ≤ a) :
      cellVal s (a+p+p+p) = cellVal s (a+p) := by
    rw [phaseVal s (a+p+p), phaseVal s (a+p), phaseVal s a,
        phasePeriodic h (a+p) (by omega),phasePeriodic h a ha]
    exact triple (phaseKind s a p) _
  have e : n-p+p = n := by omega
  simpa only [e] using aux (n-p) (by omega)
end WilyCoyote.Review
