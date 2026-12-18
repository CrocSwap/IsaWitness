/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Saved
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Add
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

theorem saved6 (s t : State)
    (hR : Ready I hI (real := real) invF words Site 6 (seeReset s))
    (hcyc : UserCycle real invF s t) : FreeObj.Saved s t :=
  Step.regKeep I hI invF words Site hCL hS4 hP hClean hDraws 6 _
      IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl
    (by decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false x6)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false x6) x6
        enc_6
    (SvebM1b.btiCases_shape _ _ _ x6 _ _ _ (CardW11.addImm_prog x6) real)
    (KitL1.addSubImm_hW false false x6) 8 (fun u => (KitL1.addSubImmU false x6 u).1)
    (KitL1.addSubImm_hWg false false x6) KitL1.userNZCV (KitL1.addSubImm_hWf_keep false x6)
    (KitL1.addSubImm_hK false false x6 (Or.inl (by decide))) (KitL1.addSubImm_hWx _ _ _)
    (fun u h => h) s t hR hcyc

theorem saved7 (s t : State)
    (hR : Ready I hI (real := real) invF words Site 7 (seeReset s))
    (hcyc : UserCycle real invF s t) : FreeObj.Saved s t :=
  Step.regKeep I hI invF words Site hCL hS4 hP hClean hDraws 7 _
      IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl
    (by decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false x7)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false x7) x7
        enc_7
    (SvebM1b.btiCases_shape _ _ _ x7 _ _ _ (CardW11.addImm_prog x7) real)
    (KitL1.addSubImm_hW false false x7) 9 (fun u => (KitL1.addSubImmU false x7 u).1)
    (KitL1.addSubImm_hWg false false x7) KitL1.userNZCV (KitL1.addSubImm_hWf_keep false x7)
    (KitL1.addSubImm_hK false false x7 (Or.inl (by decide))) (KitL1.addSubImm_hWx _ _ _)
    (fun u h => h) s t hR hcyc

theorem saved8 (s t : State)
    (hR : Ready I hI (real := real) invF words Site 8 (seeReset s))
    (hcyc : UserCycle real invF s t) : FreeObj.Saved s t :=
  Step.regKeep I hI invF words Site hCL hS4 hP hClean hDraws 8 _
      IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl
    (by decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false x8)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false x8) x8
        enc_8
    (SvebM1b.btiCases_shape _ _ _ x8 _ _ _ (CardW11.addImm_prog x8) real)
    (KitL1.addSubImm_hW false false x8) 10 (fun u => (KitL1.addSubImmU false x8 u).1)
    (KitL1.addSubImm_hWg false false x8) KitL1.userNZCV (KitL1.addSubImm_hWf_keep false x8)
    (KitL1.addSubImm_hK false false x8 (Or.inl (by decide))) (KitL1.addSubImm_hWx _ _ _)
    (fun u h => h) s t hR hcyc

theorem saved12 (s t : State)
    (hR : Ready I hI (real := real) invF words Site 12 (seeReset s))
    (hcyc : UserCycle real invF s t) : FreeObj.Saved s t :=
  Step.regKeep I hI invF words Site hCL hS4 hP hClean hDraws 12 _
      IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl
    (by decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false x12)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false x12) x12
        enc_12
    (SvebM1b.btiCases_shape _ _ _ x12 _ _ _ (CardW11.addImm_prog x12) real)
    (KitL1.addSubImm_hW false false x12) 11 (fun u => (KitL1.addSubImmU false x12 u).1)
    (KitL1.addSubImm_hWg false false x12) KitL1.userNZCV (KitL1.addSubImm_hWf_keep false x12)
    (KitL1.addSubImm_hK false false x12 (Or.inl (by decide))) (KitL1.addSubImm_hWx _ _ _)
    (fun u h => h) s t hR hcyc

theorem saved21 (s t : State)
    (hR : Ready I hI (real := real) invF words Site 21 (seeReset s))
    (hcyc : UserCycle real invF s t) : FreeObj.Saved s t :=
  Step.regKeep I hI invF words Site hCL hS4 hP hClean hDraws 21 _
      IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl
    (by decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false x21)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false x21) x21
        enc_21
    (SvebM1b.btiCases_shape _ _ _ x21 _ _ _ (CardW11.addImm_prog x21) real)
    (KitL1.addSubImm_hW false false x21) 8 (fun u => (KitL1.addSubImmU false x21 u).1)
    (KitL1.addSubImm_hWg false false x21) KitL1.userNZCV (KitL1.addSubImm_hWf_keep false x21)
    (KitL1.addSubImm_hK false false x21 (Or.inl (by decide))) (KitL1.addSubImm_hWx _ _ _)
    (fun u h => h) s t hR hcyc

theorem saved2 (s t : State)
    (hR : Ready I hI (real := real) invF words Site 2 (seeReset s))
    (hcyc : UserCycle real invF s t) : FreeObj.Saved s t :=
  Step.regKeep I hI invF words Site hCL hS4 hP hClean hDraws 2 _
      IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl
    (by decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false Push.movX29)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false Push.movX29) Push.movX29
        Push.encode_movX29
    (SvebM1b.btiCases_shape _ _ _ Push.movX29 _ _ _ (CardW11.addImm_prog Push.movX29) real)
    (KitL1.addSubImm_hW false false Push.movX29) 29
    (fun u => (KitL1.addSubImmU false Push.movX29 u).1)
    (KitL1.addSubImm_hWg false false Push.movX29) KitL1.userNZCV
    (KitL1.addSubImm_hWf_keep false Push.movX29)
    (KitL1.addSubImm_hK false false Push.movX29 (Or.inl (by decide))) (KitL1.addSubImm_hWx _ _ _)
    (fun u h => h) s t hR hcyc
end HM
end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
end
