/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunReachExec
public import IsaWitness.Release.Export.TwoRunMachineTop
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.Phases
import IsaWitness.Cycle.Export.S3V2Surge
import IsaWitness.ModelIface.Step.Export.TwoRunSpeReady
import IsaWitness.ModelIface.Step.Export.S3SyncEnd
import IsaWitness.ModelIface.Step.Export.UserEndFrame
import IsaWitness.ModelIface.Step.Export.RetWriteKeep
import IsaWitness.ModelIface.Step.Export.C2
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Core.Export.InstrFrameFacts
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.Pmu

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.TwoRunReplayReady
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle IsaWitness.Std.SveV1 IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.ModelIface.Model IsaWitness.ModelIface.Step.S3ExecChain
open IsaWitness.Std.UserView.LocAlg IsaWitness.Std.SummaryPhase0
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000
attribute [local instance] stepSupplier

open IsaWitness.Std.Cycle.Proof IsaWitness.Release.Export.TwoRunReachExec

/-- Retirement from the actual decoder output also frames registers outside the epilogue. -/
theorem finishFramed {z : State} (ready : CycleExecReady z)
    (enc : Register.__ThisInstrEnc.get z.regs = .__A64)
    (it : Register.ShouldAdvanceIT.get z.regs = false) :
    ∃ u t, (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) z = .ok () u ∧
      userEnd u = .ok () t ∧ EndOfInstructionPost z t ∧ t.regs.PSTATE.EL = 0#2 ∧
      ∀ l : Loc, (∀ w ∈ endFp, w.overlaps l = false) → Agree [l] z.regs t.regs := by
  obtain ⟨u,t,event,done,post,el,_⟩ := IsaWitness.Export.S3V2Surge.retire_of_ready
    z ready.1 ready.2 ready.1.user.el0 enc it
  exact ⟨u,t,event,done,post,el,retire_agree ready.1 ready.2 ready.1.user.el0 event done⟩

def integerWrites : List Loc :=
  BtiStep.seeFootprint ++ LdstKit.ldstWrites ++ [.pstate .DIT, .pstate .SSBS] ++
    [.nzcv,.field ._PC,.field .BTypeNext,.field .__BranchTaken,.field .Branchtypetaken,
     .bBool .SPESamplePreviousBranchAddressValid]

private def syncLocs : List Loc :=
  [.field .FeatureImpl,.bInt .__max_implemented_sveveclen,.bInt .__max_implemented_smeveclen]

private theorem sync {r q : Regs} (h : CycleSynchronousEntryConfig r)
    (eq : Agree syncLocs r q) : CycleSynchronousEntryConfig q := by
  have feat : r.FeatureImpl = q.FeatureImpl := by
    simpa [Loc.copy] using congrArg Regs.FeatureImpl (eq _ (.head _))
  have sve : Register.__max_implemented_sveveclen.get r =
      Register.__max_implemented_sveveclen.get q := by
    have := congrArg (fun a : Regs => Register.__max_implemented_sveveclen.get a)
      (eq _ (.tail _ (.head _)))
    simpa [Loc.copy] using this
  have sme : Register.__max_implemented_smeveclen.get r =
      Register.__max_implemented_smeveclen.get q := by
    have := congrArg (fun a : Regs => Register.__max_implemented_smeveclen.get a)
      (eq _ (.tail _ (.tail _ (.head _))))
    simpa [Loc.copy] using this
  simp only [CycleSynchronousEntryConfig, Exception.EntryLivenessConfig, Regime.noAArch32Above,
    ImplementationParametersWellFormed, maximumNonStreamingVectorLength, featureAt, feat, sve, sme] at h ⊢
  exact h

/-- The fetch and mid-instruction prefix establishes the replay invariants. -/
theorem start {s f m : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {d : __InstrEnc × BitVec 32} {w : BitVec 32}
    (h : FetchHyp s c acc) (reach : ReachExec s f m d w) :
    CycleExecReady m ∧ ExecFrame m.regs ∧ Register.ShouldAdvanceIT.get m.regs = false := by
  have cfg : CycleSynchronousEntryConfig m.regs := by
    apply sync h.syncCfg
    apply (reachFrame h reach).agree
    have sep : syncLocs.all (fun l => reachFp.all (fun x => !x.overlaps l)) = true := by
      decide +kernel
    intro l hl x hx
    simpa using List.all_eq_true.mp (List.all_eq_true.mp sep l hl) x hx
  obtain ⟨a,rf,fetch,mid⟩ := reach
  have fa : IsaWitness.ModelIface.Arch.S3Fetch.Facts := inferInstance
  obtain ⟨fr,ready,_,ar,_⟩ :=
    fetchInstrOk fa.singleAlt IsaWitness.Export.S4.s4_fetchInstr h rf fetch
  obtain ⟨_,same,live,_,_,enc,it,_⟩ := Facts.userMid_step f .__A64 w ready
  rw [mid] at same
  cases same
  refine ⟨live,⟨cfg,enc⟩,?_⟩
  rw [it,fr]
  change Register.ShouldAdvanceIT.get a.regs = _
  rw [ar]
  rfl

/-- Replay can write DIT, SSBS and the branch type, so its non-reset condition is separate. -/
theorem ofKeeps {s t : State} (entry : CycleExecReady s) (frame : ExecFrame s.regs)
    (it : Register.ShouldAdvanceIT.get s.regs = false)
    (kept : ∀ l : Loc, (∀ w ∈ integerWrites, w.overlaps l = false) → Agree [l] s.regs t.regs)
    (btt : BttNotReset t.regs) :
    CycleExecReady t ∧ ExecFrame t.regs ∧ Register.ShouldAdvanceIT.get t.regs = false ∧
      ∀ v, cfgAt t v = cfgAt s v := by
  have outside {ls : List Loc}
      (sep : ls.all (fun l => integerWrites.all (fun w => !w.overlaps l)) = true) :
      Agree ls s.regs t.regs := by
    intro l hl
    apply kept l _ l (.head _)
    intro w hw
    simpa using List.all_eq_true.mp (List.all_eq_true.mp sep l hl) w hw
  have stay : CycleExecReady {s with regs := t.regs} := by
    apply IsaWitness.Export.TwoRunSpeReady.ofAgree entry btt
    intro l hl sep
    apply kept l _ l (.head _)
    let direct := BtiStep.seeFootprint ++ LdstKit.ldstWrites ++ [.pstate .DIT, .pstate .SSBS] ++
      [.nzcv,.field ._PC,.field .BTypeNext,.field .__BranchTaken,.field .Branchtypetaken]
    have dis : (S3Narrow.branchReads ++ readyEqLocs).all
        (fun k => direct.all (fun w => !w.overlaps k)) = true := by decide +kernel
    intro w hw
    have split : w ∈ direct ++ [.bBool .SPESamplePreviousBranchAddressValid] := hw
    rcases List.mem_append.mp split with old | flag
    · simpa using List.all_eq_true.mp (List.all_eq_true.mp dis l hl) w old
    · rw [List.mem_singleton.mp flag]
      exact sep
  have enc := outside (ls := [.field .__ThisInstrEnc,.field .ShouldAdvanceIT]) (by decide +kernel)
  refine ⟨⟨IsaWitness.Export.RetWriteKeep.stepReady_same_regs (s := {s with regs := t.regs}) rfl stay.1,stay.2⟩,
    ⟨sync frame.1 (outside (by decide +kernel)),?_⟩,?_,?_⟩
  · have eq := congrArg Regs.__ThisInstrEnc (enc _ (.head _))
    exact (show s.regs.__ThisInstrEnc = t.regs.__ThisInstrEnc from eq).symm.trans frame.2
  · have eq := congrArg (fun r : Regs => Register.ShouldAdvanceIT.get r) (enc _ (.tail _ (.head _)))
    exact (show Register.ShouldAdvanceIT.get s.regs = Register.ShouldAdvanceIT.get t.regs from eq).symm.trans it
  · intro v
    exact IsaWitness.Export.C2.cfgAtControlLocal s t v (outside (by decide +kernel))

end IsaWitness.Release.Export.TwoRunReplayReady
