/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Saved
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Shift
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


section HM
variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]
variable
  [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
  [IsaWitness.Cycle.Proof.S3V2Top.Facts (IsaWitness.Forms.Export.Inventory.canon I hI)]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [IsaWitness.ModelIface.Step.S3Undef.Facts] [IsaWitness.ModelIface.Arch.S3ProfileOff.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  {real : Type} [SailReal real] [SailReal.Laws real]
  [IsaWitness.ModelIface.Arch.S3Straddle.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts]

variable (hCL : IsaWitness.Std.ArchFacts.CfgAtControlLocal)
  (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
  (hP : PrimNoSee) (hClean : CanonSeeClean (IsaWitness.Forms.Export.Inventory.canon I hI))
  (hDraws : ∀ (f : Form) (W : FormWitness f), (IsaWitness.Forms.Export.Inventory.canon I hI) f =
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases →
        ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

open IsaWitness.Release.Export.CardNoRetry IsaWitness.Release.Export.CardNoRetryG

theorem saved4 (s t : State)
    (hR : Ready I hI (real := real) invF words Site 4 (seeReset s))
    (hcyc : UserCycle real invF s t) : FreeObj.Saved s t :=
  Step.regKeep I hI invF words Site hCL hS4 hP hClean hDraws 4 _
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl
    (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4)) x4
            enc_4
    (SvebM1b.btiCases_shape _ _ _ x4 _ _ _ x4_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 1
    (fun u => (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4)
      (KitL1.onGpr (KitL1.gprVec u))).1)
    (KitL1.hWg_of_gpr _ 1 (fun g =>
        (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4) (KitL1.onGpr g)).1)
      (KitL1.logical_hWgA .LogicalOp_ORR false false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) (KitL1.logical_hWx _ _ _ _)
    (fun u h => h) s t hR hcyc

theorem saved5 (s t : State)
    (hR : Ready I hI (real := real) invF words Site 5 (seeReset s))
    (hcyc : UserCycle real invF s t) : FreeObj.Saved s t :=
  Step.regKeep I hI invF words Site hCL hS4 hP hClean hDraws 5 _
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl
    (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5)) x5
            enc_5
    (SvebM1b.btiCases_shape _ _ _ x5 _ _ _ x5_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 19
    (fun u => (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5)
      (KitL1.onGpr (KitL1.gprVec u))).1)
    (KitL1.hWg_of_gpr _ 19 (fun g =>
        (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5) (KitL1.onGpr g)).1)
      (KitL1.logical_hWgA .LogicalOp_ORR false false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) (KitL1.logical_hWx _ _ _ _)
    (fun u h => h) s t hR hcyc

theorem saved11 (s t : State)
    (hR : Ready I hI (real := real) invF words Site 11 (seeReset s))
    (hcyc : UserCycle real invF s t) : FreeObj.Saved s t :=
  Step.regKeep I hI invF words Site hCL hS4 hP hClean hDraws 11 _
      IsaWitness.Forms.Impl.Forms.AddSubShift.Add.data rfl
    (by decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false false x11)
    (IsaWitness.Forms.Impl.Forms.AddSubShift.resultFootprint false x11) x11
        enc_11
    (SvebM1b.btiCases_shape _ _ _ x11 _ _ _ x11_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 9
    (fun u => (IsaWitness.Forms.Impl.Forms.AddSubShift.result false false x11 (KitL1.onGpr
        (KitL1.gprVec u))).1)
    (KitL1.hWg_of_gpr _ 9 (fun g =>
        (IsaWitness.Forms.Impl.Forms.AddSubShift.result false false x11 (KitL1.onGpr g)).1)
      (KitL1.addSub_hWgA false false x11))
    KitL1.userNZCV (KitL1.addSub_hWf_keep false x11) (fun r => KitL1.flagWrite_kept _ _ _ _ r)
    (KitL1.addSub_hWx _ _ _)
    (fun u h => h) s t hR hcyc
end HM
end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
end
