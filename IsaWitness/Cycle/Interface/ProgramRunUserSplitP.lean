/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.ProgramRunUserSplit
public import IsaWitness.Cycle.Interface.S3.CensusDefs

@[expose] public noncomputable section

/-! # Cycle.ProgramRunUserSplitP: foundational (statements only; D1746, D1772.1 E1).

`FormAvoidsOk` uses one list `ls` both for a form's declared writes (`effects.writes`) and for its
calls' footprints. A data form's declared writes are the generic `userLocs`, which contain
`PSTATE.EL`; `PSTATE.EL` must be in `ls` so that the call-site context (`Debug.UserCtx`, read by
every exception-kind frame) is carried to call sites. So `FormAvoidsOk` fails for every data form
(l6-prove, 2026-12-16).

`FormAvoidsOkP` states the writes half per `setRegs` step: in every case program (each case, each
carrier, all fields), every `setRegs` footprint avoids `ls`. The calls half is unchanged. Only
`setRegs` and `call` change registers among the `Prog` constructors (`bump`, `skip`, `choose` touch
the draw counters, `peek` and `test` only read, `raise` returns an error), so the two halves cover
every register effect, given that each `setRegs g` writes only within its footprint: the census's
`framesOk` (`fp.Frames g`), which the proof uses (reviewer-2). Cards discharge the per-step half
from the census (`CensusSet`: each footprint is in `s3DataLocs` or avoids `BranchSetOK`'s sets)
together with `writes_ok`.

`formAvoidsOkP_of_formAvoidsOk` (Export) proves `FormAvoidsOk → FormAvoidsOkP`, so
`CycleKeepsUserSplitP` implies `CycleKeepsUserSplit` and supersedes it
(`docs/statements/SUPERSEDED-D1746.md`). Reviewer-2's note for the export's `Pcall`: include
`NonSecure` (for the SVC kind's frame). `Pcall` is a parameter, so this needs no change here. -/

set_option autoImplicit false

namespace IsaWitness.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof

/-- `FormAvoidsOk` with the writes half per `setRegs` step of every case program. -/
def FormAvoidsOkP (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (inv : InventoryWitnesses) (ls : List Loc) (w : BitVec 32) : Prop :=
  ∀ d : DecodedForm inv, (classify inv w = some d ∨ ∃ see, classifyAbove inv see w = some d) →
    (∀ cs ∈ d.witness.spec.cases, ∀ (real : Type) [SailReal real] (x : d.witness.spec.Fields),
      ProgSetsSat (fun _ fp => ∀ y ∈ fp, ∀ l ∈ ls, y.overlaps l = false) (cs.prog real x)) ∧
    ∀ k ∈ d.witness.effects.calls,
      ∃ ws, (CallFrames k ws ∨ CallOkUnder S P k ws) ∧ ∀ y ∈ ws, ∀ l ∈ ls, y.overlaps l = false

/-- **M1a (P5) statement**, E1: `CycleKeepsUserSplit` with `FormAvoidsOkP`. `cfgLocs` does not occur
in the body; it names the cycle frame the export proof uses (`PDetermined Pcfg cfgLocs`). -/
def CycleKeepsUserSplitP (canon : InventoryWitnesses)
    (S Scall : ∀ {α : Type}, State → Call α → Prop) (Pcfg Pcall : State → Prop)
    (cfgLocs avoidLocs : List Loc) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
    (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) (t : State) (w : BitVec 32)
    (sF : State),
    S3HypFullG canon inv (seeReset s) c acc → CfgScope (seeReset s) →
    WitnessedRetry inv (seeReset s) c acc → S3RunScope real S inv (seeReset s) →
    S3RetryScope real S inv (seeReset s) →
    __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64, w) sF →
    FormAvoidsOkP Scall Pcall inv avoidLocs w → CycleReadyKept (seeReset s) → Pcfg (seeReset s) →
    UserCycle real inv s t → CycleReadyKept (seeReset t) ∧ Pcfg (seeReset t)

/-- Non-vacuity of `CycleKeepsUserSplitP` at the card's `real`: as `CycleKeepsUserSplitWitness`,
with `FormAvoidsOkP`. -/
def CycleKeepsUserSplitPWitness (real : Type) [SailReal real] (canon : InventoryWitnesses)
    (S Scall : ∀ {α : Type}, State → Call α → Prop) (Pcfg Pcall : State → Prop)
    (avoidLocs : List Loc) : Prop :=
  ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (w : BitVec 32) (sF : State),
    S3HypFullG canon inv (seeReset s) c acc ∧ CfgScope (seeReset s) ∧
    WitnessedRetry inv (seeReset s) c acc ∧ S3RunScope real S inv (seeReset s) ∧
    S3RetryScope real S inv (seeReset s) ∧
    __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64, w) sF ∧
    FormAvoidsOkP Scall Pcall inv avoidLocs w ∧ CycleReadyKept (seeReset s) ∧ Pcfg (seeReset s)

end IsaWitness.Std.Cycle
