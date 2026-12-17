/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1Closed
public import IsaWitness.Release.Export.LtbCt0Witness
public import IsaWitness.Release.TwoRun.CycleRegFrame

/-!
# `IsaWitness.Release.Export.CT0EpilogueCard`: epilogue readiness at a user state (D2122 T6 (2c))

`epilogueReady_of_off`: with `Debug.Off` (sample idle, software step off), `Debug.UserCtx`
(EL0, AArch64 below and above) and the chip's `NonSecureCycle` (RME off, EL3 present, `SCR_EL3.NS`
set), the cycle epilogue is ready (`StepInt.CycleEpilogueReady`). This gives the CT0 card's T6
`hready` obligation, with `NonSecureCycle` carried from the entry `ChipPremises.nonSecure`. The
proof unfolds the epilogue predicates through their `Iff.rfl` pins under the closed step supplier.
Not a CT0 claim.
-/

@[expose] public section
namespace IsaWitness.Release.Export.CT0EpilogueCard
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false

/-- **T6 (2c).** A user state with debug off and a nonsecure cycle configuration is ready for the
cycle epilogue. -/
theorem epilogueReady_of_off {s : State} (off : Debug.Off s) (user : Debug.UserCtx s)
    (ns : NonSecureCycle s.regs) : StepInt.CycleEpilogueReady s := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  exact (cycleEpilogueReady_iff s).2 ⟨off.speIdle, fun _ => (cycleEndRouting_iff s).2
    ⟨ns.1, ns.2.1, ns.2.2, user.noAArch32Above, user.aa64el0,
      fun e => absurd (user.el0.symm.trans e) (by decide), off.mdscr.1⟩⟩

/-! ### D2049 witness -/

open IsaWitness.Release.Export.LtbCt0Witness in
/-- The hypotheses of `epilogueReady_of_off` hold together at the CT0 witness state `stK true`. -/
theorem epilogueReady_of_off_witness :
    ∃ s : State, Debug.Off s ∧ Debug.UserCtx s ∧ NonSecureCycle s.regs :=
  ⟨stK true, off true, user true, (chip true).nonSecure⟩

open IsaWitness.Release.Export.LtbCt0Witness IsaWitness.Release.TwoRun.CycleRegFrame in
open IsaWitness.ModelIface.Arch.S3Fetch (pipeReg setReg) in
/-- **D2049 witness of `DebugOffAgree.debugOff_of_agree`** (ct0's corekeep export) at a real
non-identity pair: `stK true` and the prefix's `pipeReg` write (`bookKeep_pipeReg`: memory, tags
and events kept, registers agree on `debugOffLocs`, `EDSCR`'s `HDE`/`TDA`/`STATUS` kept), at the
closed `SveV1Closed` instances. -/
theorem debugOff_of_agree_witness :
    ∃ (_ : IsaWitness.ModelIface.ModelFacts.ForArch), IsaWitness.ModelIface.Step.StepFacts ∧
      IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts ∧
      ∃ s t : State, Debug.Off s ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ t.events = s.events ∧
        Agree IsaWitness.ModelIface.Step.DebugOffAgree.debugOffLocs s.regs t.regs ∧
        ArmFull.Functions._get_EDSCR_Type_HDE (Exception.edscrB t.regs) =
          ArmFull.Functions._get_EDSCR_Type_HDE (Exception.edscrB s.regs) ∧
        ArmFull.Functions._get_EDSCR_Type_TDA (Exception.edscrB t.regs) =
          ArmFull.Functions._get_EDSCR_Type_TDA (Exception.edscrB s.regs) ∧
        ArmFull.Functions._get_EDSCR_Type_STATUS (Exception.edscrB t.regs) =
          ArmFull.Functions._get_EDSCR_Type_STATUS (Exception.edscrB s.regs) := by
  refine ⟨IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch, ?_⟩
  haveI := IsaWitness.Release.Export.SveV1Closed.step_StepFacts
  haveI := IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Config
  have h := bookKeep_pipeReg (stK true)
  exact ⟨inferInstance, inferInstance, stK true, setReg pipeReg () (stK true), off true, h.mem,
    h.tags, h.events, h.agree (by set_option maxRecDepth 30000 in decide), h.hde, h.tda,
    h.status⟩

end IsaWitness.Release.Export.CT0EpilogueCard
