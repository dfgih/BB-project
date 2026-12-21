import Period
import Bridge
namespace WilyCoyote.Review
open Targets
theorem audit141 : CellsTickCorrect := cellsCorrect
theorem audit143 : SignalPeriodic := signalPeriodicProof
theorem audit145 : IteratesSafeFromCells := bridge
theorem full_144_133 :
    (FullPropagation ↔ CellsSafe) ∧ (CellsSafe ↔ IteratesSafe) :=
  ⟨wcEquiv, wcEquiv.symm.trans allEquiv⟩
theorem auditBound : IteratesSafe ↔
    ∀ k n, 3 ≤ k → n+4 < 2^k → (∀ m < n, signal k m = .none) → signal k n ≠ .arrive 2 :=
  full_144_133.2.symm.trans boundedSafety
#print axioms audit141
#print axioms guarded
#print axioms audit143
#print axioms explicitPeriod
#print axioms firstTimeBound
#print axioms audit145
#print axioms full_144_133
#print axioms auditBound
end WilyCoyote.Review
