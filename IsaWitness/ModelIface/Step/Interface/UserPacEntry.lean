/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.S3Undef

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Translate
open IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.SimdAccess

namespace IsaWitness.ModelIface.Step.UserPacEntry
set_option autoImplicit false

class Facts : Prop where
  pac_take : ∀ (s : State) (phase : CycleExecReady s)
    (hLive : EntryLivenessConfig s.regs) (hNoTme : featureAt s.regs .FEAT_TME = false)
    (enc : s.regs.«__ThisInstrEnc» = .__A64) (el : BitVec 2)
    (route : (el = EL2 ∧ el2At s.regs = true) ∨ (el = EL3 ∧ hasEL3 s.regs = true)),
    ∃ (rec : ExceptionRecord) (entry t : State),
      Drive.Same s entry ∧
      Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
      AArch64_TakeException el rec s.regs._PC 0 entry =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      TrapPACUse el s = .error (.User (.Error_ExceptionTaken ())) t ∧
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

end IsaWitness.ModelIface.Step.UserPacEntry
