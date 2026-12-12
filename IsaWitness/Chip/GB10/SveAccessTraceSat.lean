/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Chip.GB10.SveAccessTrace
public import IsaWitness.Chip.GB10.SveAccessBranch
import all IsaWitness.Std.Cycle.Proof.EntrySyncEnd
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.NonMemoryExceptionHandoff
public import IsaWitness.Chip.GB10.SveGateReceipt
public import IsaWitness.Chip.GB10.SveAccessTrace
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Defs
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Chip.GB10.SveMemoryTerminal
import IsaWitness.Chip.GB10.ReleaseMemoryFaultOutcome
public import IsaWitness.Chip.GB10.SveMemoryRelease
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarMemoryExecuteBtt
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Kit.ReadyBtiStep
public import IsaWitness.Chip.GB10.SveLengthTerminal
public import IsaWitness.Chip.GB10.SveMemoryDecode
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarRegisterOffsetBtt
import all IsaWitness.Chip.GB10.BtiLiveness
public import IsaWitness.Chip.GB10.SveCntdTerminal
import all IsaWitness.Chip.GB10.SveCntdTerminal
public import IsaWitness.Chip.GB10.SveCntdAccess
public import IsaWitness.Chip.GB10.SveCntdTrap
import all IsaWitness.Chip.GB10.FpEntryLiveness
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SimdShiftRetry
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.A64EL0
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.GprResult

import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.SveAccess IsaWitness.Std.SveCount IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.Regime
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip.GB10.S3StoreOkSat
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
namespace BlockedSVE
private def fp : Footprint := [.bBitVec_64 .CPTR_EL3,.bBitVec_64 .CPTR_EL2]

private def disable (base : Regs) : Regs :=
  let r := Register.CPTR_EL3.set (_update_CPTR_EL3_Type_EZ (Register.CPTR_EL3.get base) 1#1) base
  Register.CPTR_EL2.set (_update_CPTR_EL2_Type_ZEN (Register.CPTR_EL2.get r) 0#2) r

private theorem frames : fp.Frames disable := by
  intro r
  cases r
  simp only [fp, disable, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy,
    Register.CPTR_EL2, Register.CPTR_EL3, Regs.ref_BitVec_64]
  congr 1
  funext k
  by_cases h : k = .CPTR_EL2
  · subst k; simp
  by_cases g : k = .CPTR_EL3
  · subst k; simp
  simp [h,g]

/-- A host EL0 access under CPTR_EL2.ZEN=00 reaches EL2 with an SVE syndrome. -/
theorem sve_access_trace_sat :
    ∃ (s z : State) (record : ExceptionRecord) (before : State),
      CycleExecReady s ∧ ReadyBtiStep.ExecutionConfig s.regs ∧ ThisInstrA64 s.regs ∧
      MatchesChipFull gb10 s.regs ∧ VectorEnable.el2Blocked false s.regs = true ∧
      (checkSVE .done).run s = .error (.User (.Error_ExceptionTaken ())) z ∧
      SveAccessReceipt s.regs z ∧ z.regs.__BranchTaken = true ∧
      z.regs.PSTATE.EL = EL2 ∧ record.exceptype = .Exception_SVEAccessTrap ∧
      before.regs = s.regs ∧ Iesb.Receipt Iesb.entrySub EL2 record s.regs._PC 0 before z := by
  let s := {s1 with regs := disable s1.regs}
  have phase : CycleExecReady s :=
    cycleExecReady_frames_disjoint fp disable frames s1 (by decide +kernel) s1_inv.1.1.1
  have matched : MatchesChipFull gb10 s.regs := (vheWitnessMatches (-1)).full
  have enc : ThisInstrA64 s.regs := thisInstrA64_iff.2 rfl
  have sync : CycleSynchronousEntryConfig s.regs :=
    ⟨entryLivenessConfig_of_matches matched,gb10_no_tme matched,
      featureAt_of_commonFeature (matchesChip_of_full matched) (by decide)⟩
  have cfg := execConfig_of_ready phase sync
  let mid := BtiStep.bumpsState (el2Sites s.regs) (BtiStep.bumpsState (hostSites s.regs) (bumpState 1710 s))
  have same : mid.regs = s.regs := by simp only [mid,BtiStep.bumpsState_regs,bump_regs]
  have el2 : el2At s.regs = true := by decide +kernel
  have block : VectorEnable.el2Blocked false s.regs = true := by decide +kernel
  have route : (checkSVE .done).run s = (enterTrap .Exception_SVEAccessTrap 0#25 EL2).run mid := by
    have norm : streaming s.regs = false := by decide +kernel
    have noSME : featureAt s.regs .FEAT_SME = false := by decide +kernel
    have host : hostAt s.regs = true := by decide +kernel
    simp only [testRegs, Prog.run_test, ite_true, Bool.false_eq_true, ite_false,
      checkSVE, norm, noSME, Bool.false_and, checkVectorMode, Prog.run_bump, askHost_run, bump_regs,
      host, checkVectorEL2, askEL2_run, BtiStep.bumpsState_regs, el2, block, vectorTrap,
      sveTrap, routeTrap, show (EL2 = EL1) = False by decide] <;> rfl
  have step := ((cycleExecReady_iff s).1 phase).1
  have user := userCtx_congr step.user same
  have halted : haltedAt mid.regs = false := same.symm ▸ haltedAt_of_off step.off
  have quiet : CatchQuiet s := catchQuiet_of_off s s step.off ⟨rfl,rfl,rfl,rfl⟩
  have q : CatchQuiet mid := by unfold CatchQuiet at *; rwa [same]
  obtain ⟨levels,enabled⟩ := enabledTarget EL2 mid (same.symm ▸ cfg) (.inr (.inl ⟨rfl,same.symm ▸ el2⟩))
  obtain ⟨z,ran⟩ := cntd_enterTrap_taken EL2 mid user halted q (same.symm ▸ enc)
    (same.symm ▸ matched) levels enabled
  have top := route.trans ran
  obtain ⟨record,before,kind,pa,sb,hand⟩ := enterTrap_handoff .Exception_SVEAccessTrap 0#25 EL2 mid
  rw [hand] at ran
  obtain ⟨eq,_,receipt⟩ := trapEntryReceipt EL2 record mid before sb user halted q
    (same.symm ▸ matched) levels enabled ran
  rw [same] at receipt
  exact ⟨s,z,record,before,phase,cfg,enc,matched,block,top,
    (sve_access_trace s cfg phase enc matched top rfl).2,
    (sve_access_branch s cfg phase enc matched top rfl).2,eq,kind,sb.1.trans same,receipt⟩

end BlockedSVE
end IsaWitness.Chip.GB10
