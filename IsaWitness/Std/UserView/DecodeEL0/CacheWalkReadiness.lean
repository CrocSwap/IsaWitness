/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Translate.Internal.Frames.CacheWalkStageOneFrame
public import IsaWitness.Std.UserView.DecodeEL0.CacheWalkNoUser
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Translate.Internal.Frames.CacheWalkFrame

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Kit.Tools.FootprintFrame
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Exception.Drive (Same)
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace IsaWitness.Std.UserView.Decode.CacheWalk

def walkReg : RegisterRef Regs Regs where
  get := id
  set := fun src dst => {dst with
    bank_BitVec_32 := dst.bank_BitVec_32.set .GICC_CTLR (src.bank_BitVec_32 .GICC_CTLR)
    bank_Bool := dst.bank_Bool.set .InGuardedPage (src.bank_Bool .InGuardedPage)
    bank_Int := dst.bank_Int
      |>.set .NUM_BREAKPOINTS (src.bank_Int .NUM_BREAKPOINTS)
      |>.set .NUM_WATCHPOINTS (src.bank_Int .NUM_WATCHPOINTS)
      |>.set .__num_ctx_breakpoints (src.bank_Int .__num_ctx_breakpoints)
    bank_Option_InterruptID := dst.bank_Option_InterruptID
      |>.set .__GIC_Active (src.bank_Option_InterruptID .__GIC_Active)
      |>.set .__GIC_Pending (src.bank_Option_InterruptID .__GIC_Pending) }
theorem walkReg_eq (s r : Regs) : walkReg.set r s = Footprint.restore walkWrites r s := by
  simp only [walkReg, walkWrites, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy]

write_keep WalkKeep : walkReg

#prop_gen ArmFull.Functions.EDSCR_read WalkKeep IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto by
  write_keep_tac WalkKeep IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto
#prop_gen ArmFull.Functions.EDECCR_read WalkKeep IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto by
  write_keep_tac WalkKeep IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto
#prop_gen ArmFull.Functions.StatisticalProfilingEnabled WalkKeep IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto by
  write_keep_tac WalkKeep IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto
#prop_gen ArmFull.Functions.BranchRecordAllowed WalkKeep IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto by
  write_keep_tac WalkKeep IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto

theorem stepReady_walkPatch (s : State) (r : Regs) (h : StepReady s) :
    StepReady (W walkReg r s) := by
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  refine ⟨⟨h.off.mdscr, ⟨⟨word, ?_, hde, tda, status⟩, ?_, h.off.noHalt.edecr⟩,
      ?_, h.off.speIdle, ?_⟩,
    ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding,
      h.user.aa64el0, h.user.pmuCounters⟩,
    ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩
  · exact CycleAddress.answers_write ((WalkKeep.iff _).1 (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.EDSCR_read _)) s r edscr
  · exact CycleAddress.answers_write ((WalkKeep.iff _).1 (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.EDECCR_read _)) s r h.off.noHalt.edeccr
  · exact CycleAddress.answers_write ((WalkKeep.iff _).1 (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.StatisticalProfilingEnabled _))
      s r h.off.speOff
  · exact CycleAddress.answers_write ((WalkKeep.iff _).1 (IsaWitness.Std.UserView.Decode.CacheWalk.WalkAuto.ArmFull.Functions.BranchRecordAllowed _))
      s r h.off.brbeOff

/-- The walk may update MMIO and debug bookkeeping on an early return. The resulting state still
satisfies the incoming cycle phase. -/
theorem execReady_of_snapshot {s t : State} (phase : CycleExecReady s) (same : walkSnapshot t = walkSnapshot s) :
    CycleExecReady t := by
  let patch := W walkReg t.regs s
  have regEq : patch.regs = t.regs := (walkReg_eq s.regs t.regs).trans (patch_actual same)
  obtain ⟨step, security⟩ := (cycleExecReady_iff s).1 phase
  have next : StepReady patch := stepReady_walkPatch s t.regs step
  have ns : NonSecureCycle patch.regs := security
  exact Decode.cycleExecReady_sameRegs regEq.symm ((cycleExecReady_iff patch).2 ⟨next, ns⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.UserView.Decode.CacheWalk.stageTwo_snapshot,IsaWitness.Std.UserView.Decode.CacheWalk.stageOne_snapshot" in
source_footprint_frame fullTranslate_snapshot :
  (fun (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) =>
    AArch64_FullTranslate va acc aligned) using walkSnapshot

theorem fullTranslate_execReady (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (s : State)
    (phase : CycleExecReady s) :
    CycleExecReady (stateOf (AArch64_FullTranslate va acc aligned s)) :=
  execReady_of_snapshot phase (fullTranslate_snapshot va acc aligned s)

/-- Every exit retains its cycle phase and avoids SEE and SError, including failures
while accessing an unbacked translation descriptor. -/
theorem fullTranslate_outcome (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool)
    (s : State) (phase : CycleExecReady s) : DecoderOutcome (AArch64_FullTranslate va acc aligned) s := by
  have ready := fullTranslate_execReady va acc aligned s phase
  have clean := fullTranslate_noUser va acc aligned
  refine ⟨fun b t actual => clean s (.Error_SError b) t actual, ?_, ?_⟩
  · cases h : AArch64_FullTranslate va acc aligned s with
    | ok => trivial
    | error e t => cases e <;> first | trivial | exact False.elim (clean s _ t h)
  · cases h : AArch64_FullTranslate va acc aligned s with
    | ok v t => exact cycleOutcomeReady_ok_iff.2 (by simpa only [h, stateOf] using ready)
    | error e t =>
      have valid : CycleExecReady t := by simpa only [h, stateOf] using ready
      cases e <;> first | exact valid | exact False.elim (clean s _ t h)

end IsaWitness.Std.UserView.Decode.CacheWalk
end
