/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseDirectBranch

import all IsaWitness.Std.Forms.Branch.RET
import all IsaWitness.Std.Forms.Branch.BLR
import all IsaWitness.Std.UserView.Decode.Forms.Internal.BranchNoME

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.Branch
open IsaWitness.Std.SimdAccess
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

/-- The actual RET decoder carries normal readiness after its branch and epilogue readiness after BTI. -/
theorem gb10_ret_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : RET.Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady RET.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : RET.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [4009] {s with regs := Register.SEE.set RET.form.seeIndex s.regs}
      ∀ t, RET.body x after = .ok () t → Extra t) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  gb10_ordinaryBranch_selected RET.decode_eq
    (fun x s cfg phase matched => ret_body_ready x s cfg phase (gb10_no_gcs matched)) x s phase ready latch chip word extra

/-- The actual BR decoder carries normal readiness after its branch and epilogue readiness after BTI. -/
theorem gb10_br_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : BR.Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady BR.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : BR.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [4007] {s with regs := Register.SEE.set BR.form.seeIndex s.regs}
      ∀ t, BR.body x after = .ok () t → Extra t) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  gb10_ordinaryBranch_selected BR.decode_eq
    (fun x s cfg phase _ => br_body_ready x s cfg phase) x s phase ready latch chip word extra

/-- The actual BLR decoder carries normal readiness after its branch and epilogue readiness after BTI. -/
theorem gb10_blr_selected {real : Type} [SailReal real] {Extra : State → Prop}
    (x : BLR.Fields) (s : State) (phase : CycleExecReady s) (ready : UserReady BLR.form s)
    (latch : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (word : BLR.encode x = Register.«__ThisInstr».get s.regs)
    (extra :
      let after := BtiStep.bumpsState [4005] {s with regs := Register.SEE.set BLR.form.seeIndex s.regs}
      ∀ t, BLR.body x after = .ok () t → Extra t) :
    let action : SailM Unit := __DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)
    AvoidsSErrorAt action s ∧
      CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady (action s) :=
  gb10_ordinaryBranch_selected BLR.decode_eq
    (fun x s cfg phase matched => blr_body_ready x s cfg phase (gb10_no_gcs matched)) x s phase ready latch chip word extra

end IsaWitness.Chip.GB10
end
