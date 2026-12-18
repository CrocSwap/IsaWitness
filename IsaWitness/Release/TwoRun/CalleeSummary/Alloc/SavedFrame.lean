/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Saved
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Cycles
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.SavedLocs
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.TwoRun.CalleeSummary.Alloc
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
set_option linter.unusedSectionVars false
set_option autoImplicit false



open IsaWitness.Release IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.ModelIface.Step.S3ExecChain (userMidFp)

private theorem zreach : ∀ l ∈ zLocs, ∀ x ∈ prefixFp ++ fetchFp ++ userMidFp,
    x.overlaps l = false := by decide +kernel

private theorem zend : ∀ l ∈ zLocs, ∀ x ∈ endFp, x.overlaps l = false := by decide +kernel

private theorem saved_of_agree {s t : State} (h : Agree zLocs (seeReset s).regs t.regs) :
    FreeObj.Saved s t := by
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have eq := congrArg (fun r : Regs => r._Z[i]) (h (.z i) (by simp [zLocs]))
    have hz : s.regs._Z[i] = t.regs._Z[i] := by simpa [Loc.copy, seeReset] using eq
    rw [hz]
  · exact (congrArg Regs.FPCR (h (.field .FPCR) (by decide))).symm
  · exact (congrArg (fun r : Regs => r.PSTATE.DIT) (h (.pstate .DIT) (by decide))).symm
  · exact (congrArg (fun r : Regs => r.PSTATE.SSBS) (h (.pstate .SSBS) (by decide))).symm
  · have eq := congrArg (fun r : Regs => r.bank_BitVec_64 .TPIDR_EL0)
      (h (.bBitVec_64 .TPIDR_EL0) (by decide))
    simpa [Loc.copy, seeReset] using eq.symm
  · have eq := congrArg (fun r : Regs => r.bank_BitVec_64 .TPIDRRO_EL0)
      (h (.bBitVec_64 .TPIDRRO_EL0) (by decide))
    simpa [Loc.copy, seeReset] using eq.symm

theorem saved_of_avoids {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {w : BitVec 32} {sF : State} (B : Start real inv s c acc w sF)
    (hav : FormAvoidsOkPL @scallPT userPcall inv (avoidLocs ++ zLocs) w)
    (hcyc : UserCycle real inv s t) : FreeObj.Saved s t := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  haveI := s3V2Leaves_of_remaining
  haveI : IsaWitness.Cycle.Proof.S3V2Top.Facts IsaWitness.Release.Export.L6Retry.fullInventory :=
    s3V2Facts_of_remaining IsaWitness.Release.Export.L6Retry.fullInstance rfl
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  exact saved_of_agree (cycle_agree_splitPL zreach zend (fun _ h => List.mem_append_right _ h)
    (fun a b h => userPcall_det a b (agree_sub (fun _ he => List.mem_append_left _ he) h))
    hS4 B.H B.hcs B.hWR B.hRS (runScopePT B.H B.hRS) (retryScopePT B.H B.hRT)
    (userPcall_at_exec hS4 B.H B.hK B.hP) B.hfetch hav hcyc)

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
end
