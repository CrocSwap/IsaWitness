/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.EntryReturn
public import IsaWitness.Std.Release.Premises.FetchProjection
public import IsaWitness.Std.Cycle.Proof.S3SvcElrV
public import IsaWitness.Std.Cycle.Proof.S3UndefinedElrV
public import IsaWitness.Std.Cycle.Proof.S3SvcProjFrame
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

/-!
# SVC and UNDEFINED entries: the projected registers back to the cycle start (pipeline D367 / A40, burn-5)

* `projRegs_svc_end`: SVC raised at a call state `u` of the exact-footprint run (`ExecInvW svcFp sX u`): the entry
  state's projection, with the reported PC rewound by 4 once, is the cycle-start projection.
* `projRegs_undefined_end`: decode-time UNDEFINED at the pre-decode state `sX`: the entry state's projection is the
  cycle-start projection.
Composition of modsys's `callSupervisor_call_takenElrV` / `undefined_entryV2ElrV` (outcome, ELR, low lanes at the
actual entry call), pipeline's `projRegs_of_svc` / `projRegs_of_retryEntry` / `projRegs_of_reachExec`, and burn-5's
`projRegs_svc_call`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof IsaWitness.Std.Exception

namespace IsaWitness.Std.Release
set_option autoImplicit false

public section

/-- **SVC, end to end.** -/
theorem projRegs_svc_end {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) {u : State} (hI : ExecInvW svcFp sX u) (imm : BitVec 16)
    (hSync : CycleSynchronousEntryConfig u.regs) (hA64 : ThisInstrA64 u.regs) :
    ∃ t, AArch64_CallSupervisor imm u = .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t ∧
      { projRegs t with pc := (projRegs t).pc - 4 } = projRegs s := by
  have hExec : CycleExecReady u := hI.1.1.1
  obtain ⟨t, before, hrun, hep, same, hout, helr, hv⟩ := callSupervisor_call_takenElrV imm u hExec hSync hA64
  refine ⟨t, hrun, hep, ?_⟩
  rw [projRegs_of_svc hExec.1.user.el0 hExec.1.user.aarch64 same hout hv helr, projRegs_svc_call hI,
    projRegs_of_reachExec H hReach]

/-- **Decode-time UNDEFINED, end to end.** -/
theorem projRegs_undefined_end {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) {sF sX : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (hReach : ReachExec s sF sX drawn w) (phase : CycleExecReady sX)
    (controls : CycleSynchronousEntryConfig sX.regs) (kernel : KernelMaintainedCfg sX.regs)
    (enc : __InstrEnc) (w' : BitVec 32) (ex : exception)
    (trapped : (IsUNDEFINED ex || IsUNPREDICTABLE ex) = true) :
    ∃ t, execHandler enc w' ex sX = .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t ∧
      projRegs t = projRegs s := by
  obtain ⟨t, hrun, hout, -, hep, helr, hv⟩ := undefined_entryV2ElrV sX phase controls kernel enc w' ex trapped
  refine ⟨t, hrun, hep, ?_⟩
  rw [projRegs_of_retryEntry (extra := []) phase.1.user.el0 phase.1.user.aarch64 hout (by decide) hv helr,
    projRegs_of_reachExec H hReach]

end

end IsaWitness.Std.Release
