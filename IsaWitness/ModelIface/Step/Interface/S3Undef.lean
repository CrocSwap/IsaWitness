/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Exception.Iesb
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.SimdAccess

namespace IsaWitness.ModelIface.Step.S3Undef
set_option autoImplicit false

/-- [F] (D903): Step-layer undefined/BTI entry and SEE-update helpers for `Cycle.Proof.S3V2`. -/
class Facts : Prop where
  undef_take : ∀ (s : State) (phase : CycleExecReady s)
    (hLive : EntryLivenessConfig s.regs) (hNoTme : featureAt s.regs .FEAT_TME = false),
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (entry t : State),
      (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_Uncategorized ∧
      Drive.Same s entry ∧
      Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
      AArch64_TakeException el rec s.regs._PC 0 entry =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      AArch64_UndefinedFault () s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 entry t ∧
      Register.SPESampleInFlight.get t.regs = false ∧
      (t.regs.ShouldAdvanceSS = true →
        featureAt t.regs .FEAT_RME = false ∧
        haveEL t.regs EL3 = true ∧
        _get_SCR_EL3_Type_NS (Register.SCR_EL3.get t.regs) = 1#1 ∧
        noAArch32Above t.regs ∧ featureAt t.regs .FEAT_AA64EL0 = true ∧
        (t.regs.PSTATE.EL = EL2 → el2At t.regs = true) ∧
        _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get t.regs) = 0#1)
  bti_take : ∀ (s : State) (phase : CycleExecReady s)
    (hLive : EntryLivenessConfig s.regs) (hNoTme : featureAt s.regs .FEAT_TME = false)
    (hA64 : s.regs.«__ThisInstrEnc» = .__A64)
    (hNoIT : Register.ShouldAdvanceIT.get s.regs = false),
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (entry t : State),
      (el = 1#2 ∨ el = 2#2) ∧
      rec.exceptype = .Exception_BranchTarget ∧
      Drive.Same s entry ∧
      Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
      AArch64_TakeException el rec s.regs._PC 0 entry =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      AArch64_BranchTargetException (pcBits s) s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 entry t ∧
      Register.ShouldAdvanceIT.get t.regs = false ∧
      Register.__ThisInstrEnc.get t.regs = .__A64 ∧
      Register.SPESampleInFlight.get t.regs = false ∧
      (t.regs.ShouldAdvanceSS = true →
        featureAt t.regs .FEAT_RME = false ∧
        haveEL t.regs EL3 = true ∧
        _get_SCR_EL3_Type_NS (Register.SCR_EL3.get t.regs) = 1#1 ∧
        noAArch32Above t.regs ∧ featureAt t.regs .FEAT_AA64EL0 = true ∧
        (t.regs.PSTATE.EL = EL2 → el2At t.regs = true) ∧
        _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get t.regs) = 0#1)
  see_ready : ∀ {s : State} (v : Int), CycleExecReady s →
    CycleExecReady {s with regs := Register.SEE.set v s.regs}
  see_cfgAt : ∀ (s : State) (v : Int) (va : BitVec 64),
    Translate.cfgAt {s with regs := Register.SEE.set v s.regs} va = Translate.cfgAt s va
  see_same_ready : ∀ {s s' : State}, s'.regs = s.regs → s'.mem = s.mem →
    s'.tags = s.tags → s'.events = s.events → CycleExecReady s → CycleExecReady s'
  see_same_cfgAt : ∀ {s s' : State} (va : BitVec 64), s'.regs = s.regs →
    Translate.cfgAt s' va = Translate.cfgAt s va

end IsaWitness.ModelIface.Step.S3Undef
