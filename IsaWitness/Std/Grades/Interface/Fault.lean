/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Grades.Interface.CT0

/-!
# FR0 / FR1 Fault-Free Functional Templates & FR2 Single-Fault Model (D1640, [F])

Follows `security-grades-approved.md` verbatim:
- `FR0`: independent output check on every return path, correct in the
  **fault-free** model (NOT a fault-model statement).
- `FR1`: redundancy (key-integrity check before use; duplicated or fail-closed
  critical comparisons), correct in the **fault-free** model.
- `FR2`: single-fault resistance under a fault model (`FaultKind`,
  `FaultSchedule 1`, `FaultedRun`: no single skipped/corrupted instruction
  yields an accepted wrong output).
-/
@[expose] public noncomputable section
open IsaWitness.Std
namespace IsaWitness.Std.Grades
set_option autoImplicit false

/-- **FR0 (Independent Output Check — Fault-Free Model)**. -/
def FR0 (step : StepRel) (inv halted : State → Prop)
    (outputCheckAccepted specOk : State → State → Prop) : Prop :=
  ∀ n s t obs, inv s → RunToHalt step halted n s t obs →
    outputCheckAccepted s t → specOk s t

/-- **FR1 (Redundancy — Fault-Free Model)**. -/
def FR1 (step : StepRel) (inv halted : State → Prop)
    (outputCheckAccepted keyIntegrityChecked redundantCompareOk specOk : State → State → Prop) :
    Prop :=
  FR0 step inv halted outputCheckAccepted specOk ∧
  ∀ n s t obs, inv s → RunToHalt step halted n s t obs →
    outputCheckAccepted s t → keyIntegrityChecked s t ∧ redundantCompareOk s t

/-- Architectural fault primitives for FR2 (single-fault resistance). -/
inductive FaultKind where
  | skipInsn
  | regBitFlip (regIdx : Fin 31) (bit : Fin 64)
  | flagFlip (field : PField)
  | memBitFlip (pa : Nat) (bit : Fin 8)
  | branchInvert
  deriving DecidableEq, Repr

/-- A fault injected at cycle `cycle` of kind `kind`. -/
structure FaultEvent where
  cycle : Nat
  kind : FaultKind
  deriving DecidableEq, Repr

/-- A fault schedule bounded by `budget` injected faults. -/
structure FaultSchedule (budget : Nat) where
  events : List FaultEvent
  withinBudget : events.length ≤ budget

/-- Fault-injected step relation (instantiated per fault model). -/
abbrev FaultStepRel := FaultKind → State → State → Prop

/-- `n`-step run under fault schedule `fs`. -/
inductive FaultedRun (step : StepRel) (fstep : FaultStepRel) :
    List FaultEvent → Nat → State → State → Prop where
  | zero (fs : List FaultEvent) (s : State) : FaultedRun step fstep fs 0 s s
  | normal {fs : List FaultEvent} {n : Nat} {s m t : State} :
      step s m → FaultedRun step fstep fs n m t → FaultedRun step fstep fs (n + 1) s t
  | fault {f : FaultEvent} {fs : List FaultEvent} {n : Nat} {s m t : State} :
      fstep f.kind s m → FaultedRun step fstep fs n m t →
      FaultedRun step fstep (f :: fs) (n + 1) s t

/-- **FR2 (Single-Fault Resistance under a Fault Model)**. -/
def FR2 (step : StepRel) (fstep : FaultStepRel) (inv halted aborted : State → Prop)
    (outputEq : State → State → Prop) : Prop :=
  ∀ (sched : FaultSchedule 1) (n : Nat) (s t₀ t : State) (obs : TraceObs),
    inv s → RunToHalt step halted n s t₀ obs →
    FaultedRun step fstep sched.events n s t →
    aborted t ∨ outputEq t t₀

end IsaWitness.Std.Grades
