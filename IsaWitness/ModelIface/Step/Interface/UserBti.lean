/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.S3Undef

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.SimdAccess

namespace IsaWitness.ModelIface.Step.UserBti
set_option autoImplicit false

class Facts : Prop where
  bti_take : ∀ (va : BitVec 52) (s : State) (phase : CycleExecReady s)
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
      AArch64_BranchTargetException va s = .error (.User (.Error_ExceptionTaken ())) t ∧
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

end IsaWitness.ModelIface.Step.UserBti
