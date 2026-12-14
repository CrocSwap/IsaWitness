/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.Arch.Interface.Exception.EntryLiveness
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.AbortSyndromeRuns
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.SimdAccess

namespace IsaWitness.ModelIface.Step.S3DataAbort
set_option autoImplicit false

/-- [F] (D903): Step-layer data-abort / alignment-abort entry & register-only readiness facts. -/
class Facts : Prop where
  cycleExecReady_sameRegs : ∀ {s t : State}, t.regs = s.regs →
    CycleExecReady s → CycleExecReady t
  dataAbort_take : ∀ (s before : State) (va : BitVec 64) (fault : FaultRecord),
    CycleExecReady s → EntryLivenessConfig s.regs →
    featureAt s.regs .FEAT_TME = false → featureAt s.regs .FEAT_NV2 = false →
    s.regs.«__ThisInstrEnc» ≠ .__T16 →
    before.regs = s.regs → TranslationFaultShape fault →
    (fault.access.acctype == .AccessType_IFETCH) = false →
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (entry tE : State),
      (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_DataAbort ∧
      entry.regs = s.regs ∧ entry.mem = before.mem ∧ entry.tags = before.tags ∧
      Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
      AArch64_TakeException el rec before.regs._PC 0 entry =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) tE ∧
      tE.regs.PSTATE.EL = el ∧
      Iesb.Receipt Iesb.entrySub el rec before.regs._PC 0 entry tE ∧
      Register.ShouldAdvanceIT.get tE.regs = Register.ShouldAdvanceIT.get s.regs ∧
      tE.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» ∧
      Register.SPESampleInFlight.get tE.regs = false ∧
      (tE.regs.ShouldAdvanceSS = true →
        featureAt tE.regs .FEAT_RME = false ∧ haveEL tE.regs EL3 = true ∧
        _get_SCR_EL3_Type_NS (Register.SCR_EL3.get tE.regs) = 1#1 ∧
        noAArch32Above tE.regs ∧ featureAt tE.regs .FEAT_AA64EL0 = true ∧
        (tE.regs.PSTATE.EL = EL2 → el2At tE.regs = true) ∧
        _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get tE.regs) = 0#1)
  alignmentAbort_take : ∀ (s before : State) (va : BitVec 64) (acc : AccessDescriptor),
    CycleExecReady s → EntryLivenessConfig s.regs →
    featureAt s.regs .FEAT_TME = false → featureAt s.regs .FEAT_NV2 = false →
    s.regs.«__ThisInstrEnc» ≠ .__T16 →
    before.regs = s.regs → acc.ls64 = false →
    (acc.acctype == .AccessType_IFETCH) = false →
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (entry tE : State),
      (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_DataAbort ∧
      entry.regs = s.regs ∧ entry.mem = before.mem ∧ entry.tags = before.tags ∧
      Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
      AArch64_TakeException el rec before.regs._PC 0 entry =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      (do let f ← AlignmentFault acc; AArch64_Abort va f) before =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      tE.regs.PSTATE.EL = el ∧
      Iesb.Receipt Iesb.entrySub el rec before.regs._PC 0 entry tE ∧
      Register.ShouldAdvanceIT.get tE.regs = Register.ShouldAdvanceIT.get s.regs ∧
      tE.regs.«__ThisInstrEnc» = s.regs.«__ThisInstrEnc» ∧
      Register.SPESampleInFlight.get tE.regs = false ∧
      (tE.regs.ShouldAdvanceSS = true →
        featureAt tE.regs .FEAT_RME = false ∧ haveEL tE.regs EL3 = true ∧
        _get_SCR_EL3_Type_NS (Register.SCR_EL3.get tE.regs) = 1#1 ∧
        noAArch32Above tE.regs ∧ featureAt tE.regs .FEAT_AA64EL0 = true ∧
        (tE.regs.PSTATE.EL = EL2 → el2At tE.regs = true) ∧
        _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get tE.regs) = 0#1)

end IsaWitness.ModelIface.Step.S3DataAbort
