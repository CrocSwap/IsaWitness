/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.UserPacEntry
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.S3Undef
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.PacEntry
@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Mem
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Exception
open IsaWitness.Std.UserView IsaWitness.Std.SimdAccess

namespace IsaWitness.ModelIface.Step.S3Undef
set_option autoImplicit false
variable [IsaWitness.ModelIface.Step.StepFacts]

theorem pacFail_take (s : State) (phase : CycleExecReady s)
    (hLive : EntryLivenessConfig s.regs) (hNoTme : featureAt s.regs .FEAT_TME = false)
    (enc : s.regs.__ThisInstrEnc = .__A64) (code : BitVec 2) :
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (entry t : State),
      (el = EL1 ∨ el = EL2 ∨ el = EL3) ∧
      Drive.Same s entry ∧
      Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
      AArch64_TakeException el rec s.regs._PC 0 entry =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      AArch64_PACFailException code s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 entry t ∧
      Register.SPESampleInFlight.get t.regs = false ∧
      (t.regs.ShouldAdvanceSS = true →
        featureAt t.regs .FEAT_RME = false ∧
        haveEL t.regs EL3 = true ∧
        _get_SCR_EL3_Type_NS (Register.SCR_EL3.get t.regs) = 1#1 ∧
        noAArch32Above t.regs ∧ featureAt t.regs .FEAT_AA64EL0 = true ∧
        (t.regs.PSTATE.EL = EL2 → el2At t.regs = true) ∧
        _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get t.regs) = 0#1) := by
  let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have levels : target = EL1 ∨ target = EL2 := by
    unfold target; rw [undefTarget_eq]; split <;> simp
  have hEl2 : target = EL2 → (el2Enabled s).1 = true := undefTarget_el2 _ _
  exact ⟨target, by
    obtain ⟨rec, entry, t, rest⟩ := routed_take_pf s phase hLive hNoTme enc target
      (levels.imp_right Or.inl) hEl2 (by simp [EntryReportKind])
      (Decode.pacFail_handoff code s phase.1.user)
    exact ⟨rec, entry, t, levels.imp_right Or.inl, rest⟩⟩

end IsaWitness.ModelIface.Step.S3Undef
