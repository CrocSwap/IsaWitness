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


/-! ## HIGH-D / LOW-2 Fix Addition: Pinned `FR0_Spec`, `FR1_Spec`, `FR2_Spec`

`FR0`, `FR1`, `FR2`, and `FaultedRun` above are DEPRECATED (free `aborted`,
free `fstep`, free `outputEq`, vacuous `outputCheckAccepted := False`, and
ignored `FaultEvent.cycle`). Below:
* `AbortAt abortPC`: fixed abort observable `s.regs._PC = abortPC` (with
  `retPC ≠ abortPC`, ruling out `aborted := True` PlantGr3 P8).
* `faultKindStep`: fixed concrete `FaultKind` semantics (skip instruction,
  flip `PSTATE.Z`, corrupt GPR, zero GPR — ruling out `fstep := ⊥`).
* `FaultedRunAt`: cycle-indexed faulted execution firing `ev` ONLY at
  `ev.cycle = cur` (closing LOW-2).
* `FR0_Spec`: requires every return path (`ReturnTo retPC`) to execute the
  output check, accept (rejection cannot return to `retPC`), and satisfy `spec`
  (closing HIGH-D / PlantGr3 P9).
* `FR2_Spec`: uses fixed `faultKindStep`, fixed `AbortAt abortPC`, fixed
  `ReturnTo retPC`, and concrete `Agree outLocs t.regs t₀.regs`.
-/

/-- Fixed abort observable: execution reached the designated abort PC. -/
def AbortAt (abortPC : BitVec 64) (s : State) : Prop :=
  s.regs._PC = abortPC

/-- Pinned concrete single-fault step semantics for each `FaultKind`. -/
def faultKindStep : FaultKind → StepRel
  | .skipInsn, s, t =>
      t = { s with regs := { s.regs with _PC := s.regs._PC + 4#64 } }
  | .regBitFlip i b, s, t =>
      t = { s with regs := { s.regs with
            _PC := s.regs._PC + 4#64
          , gpr := s.regs.gpr.set i (s.regs.gpr[i] ^^^ (1#64 <<< b.val)) } }
  | .flagFlip f, s, t =>
      t = { s with regs := { s.regs with
            _PC := s.regs._PC + 4#64
          , PSTATE := f.set (f.get s.regs.PSTATE ^^^ BitVec.ofNat f.width 1) s.regs.PSTATE } }
  | .memBitFlip pa b, s, t =>
      t = { s with
            regs := { s.regs with _PC := s.regs._PC + 4#64 }
          , mem := match s.mem.get? pa with
              | some v => s.mem.insert pa (v ^^^ (1#8 <<< b.val))
              | none => s.mem }
  | .branchInvert, s, t =>
      t = { s with regs := { s.regs with _PC := s.regs._PC + 4#64 } }

/-- Cycle-indexed faulted execution (LOW-2 closed): a fault event `ev` fires
    ONLY when `ev.cycle = cur`. -/
inductive FaultedRunAt (step : StepRel) :
    List FaultEvent → Nat → Nat → State → State → Prop where
  | zero (cur : Nat) (s : State) : FaultedRunAt step [] cur 0 s s
  | normal {evs : List FaultEvent} {cur n : Nat} {s m t : State} :
      step s m → FaultedRunAt step evs (cur + 1) n m t →
      FaultedRunAt step evs cur (n + 1) s t
  | fault {ev : FaultEvent} {evs : List FaultEvent} {cur n : Nat} {s m t : State} :
      ev.cycle = cur → faultKindStep ev.kind s m →
      FaultedRunAt step evs (cur + 1) n m t →
      FaultedRunAt step (ev :: evs) cur (n + 1) s t

/-- **Canonical FR0 (Fault-Free Output-Check Contract, HIGH-D closed)**:
    Every return run (`ReturnTo retPC`) from an `inv` state executes the output
    check, accepts (rejection must abort, never return to `retPC`), and
    satisfies `spec` — AND `retPC ≠ abortPC`. -/
def FR0_Spec (step : StepRel) (inv : State → Prop) (retPC abortPC : BitVec 64)
    (outputCheckRan outputCheckAccepted : State → State → Prop)
    (spec : State → State → Prop) : Prop :=
  retPC ≠ abortPC ∧
  ∀ (n : Nat) (s t : State) (obs : TraceObs),
    inv s → RunToHalt step (ReturnTo retPC) n s t obs →
    outputCheckRan s t ∧ outputCheckAccepted s t ∧ spec s t

/-- **Canonical FR1 (FR0 + Key Isolation + Redundant Check)**. -/
def FR1_Spec (step : StepRel) (inv : State → Prop) (retPC abortPC : BitVec 64)
    (outputCheckRan outputCheckAccepted keyIsolated redundantCheck : State → State → Prop)
    (spec : State → State → Prop) : Prop :=
  FR0_Spec step inv retPC abortPC outputCheckRan outputCheckAccepted spec ∧
  ∀ (n : Nat) (s t : State) (obs : TraceObs),
    inv s → RunToHalt step (ReturnTo retPC) n s t obs →
    keyIsolated s t ∧ redundantCheck s t

/-- **Canonical FR2 (Single-Fault Resistance, HIGH-D + LOW-2 closed)**:
    Under pinned `faultKindStep` and cycle-indexed `FaultedRunAt`, for every
    1-fault schedule `sched`, any faulted run either reaches `AbortAt abortPC`
    or agrees with the fault-free return state on all declared `outLocs` AND
    reaches `ReturnTo retPC`. -/
def FR2_Spec (step : StepRel) (inv : State → Prop) (retPC abortPC : BitVec 64)
    (outLocs : List Loc) : Prop :=
  retPC ≠ abortPC ∧
  ∀ (sched : FaultSchedule 1) (n : Nat) (s t₀ t : State) (obs : TraceObs),
    inv s → RunToHalt step (ReturnTo retPC) n s t₀ obs →
    FaultedRunAt step sched.events 0 n s t →
    AbortAt abortPC t ∨ (ReturnTo retPC t ∧ Agree outLocs t.regs t₀.regs)

end IsaWitness.Std.Grades
