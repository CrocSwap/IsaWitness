/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.FrameFacts
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.MrsArm
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.LdrRegLine
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Cases
public import IsaWitness.Release.Export.CardRegArm
public import IsaWitness.Release.Export.CardBranchArm
public import IsaWitness.Release.Export.KitL1Arm
public import IsaWitness.Release.Export.KitL1Arms
public import IsaWitness.Release.Export.LineCert.Progress
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open Alloc (invF raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false



open Push (subsImm_prog)
open IsaWitness.Forms.Impl

open DecRef (lsrX9 lsrX9_hm ubfxX10 ubfxX10_hm movX1 movX1_prog andX9 andX9_prog subsW8)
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
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws
omit hCL hP hClean hDraws in
theorem arm_0 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 0 u) : CardCycle.FormRunOkAt real invF u (words 0) := by
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 0) _ rfl (by decide +kernel) _ _ ks hc x0
    enc_0 32 32 false 0#5 9#5 4#64 prog_0 hs.1

omit hCL hP hClean hDraws in
theorem arm_1 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 1 u) : CardCycle.FormRunOkAt real invF u (words 1) :=
  KitL1.ubfmArm I hI hcanon u (words 1) (by decide +kernel) lsrW8 (by decide +kernel)
    (by decide +kernel) lsrW8_hm (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s'
        hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_2 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 2 u) : CardCycle.FormRunOkAt real invF u (words 2) :=
  CardRegArm.regArm I hI hcanon _ IsaWitness.Forms.Impl.Forms.AddSubImm.Subs.data rfl u (words 2)
      (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult true true cmp247)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true cmp247) cmp247 (by
        decide +kernel)
    (SvebM1b.btiCases_shape _ _ _ cmp247 _ _ _ (subsImm_prog cmp247) real)
    (KitL1.addSubImm_hWel true true cmp247)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_3 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 3 u) : CardCycle.FormRunOkAt real invF u (words 3) := by
  exact KitBranch.bcondArm I hI hcanon hS4 H (words 3) (by decide +kernel) ⟨17#19, 13#4⟩
    (by decide +kernel) (fun sF sX drawn reach s' hs' => hs sX ⟨sF, drawn, reach⟩ s' hs')

omit hCL hP hClean hDraws in
theorem arm_4 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 4 u) : CardCycle.FormRunOkAt real invF u (words 4) :=
  CardRegArm.regArm I hI hcanon _ IsaWitness.Forms.Impl.Forms.AddSubImm.Subs.data rfl u (words 4)
      (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult true true cmp245)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true cmp245) cmp245 (by
        decide +kernel)
    (SvebM1b.btiCases_shape _ _ _ cmp245 _ _ _ (subsImm_prog cmp245) real)
    (KitL1.addSubImm_hWel true true cmp245)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_5 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 5 u) : CardCycle.FormRunOkAt real invF u (words 5) := by
  exact KitBranch.bcondArm I hI hcanon hS4 H (words 5) (by decide +kernel) ⟨16#19, 0#4⟩
    (by decide +kernel) (fun sF sX drawn reach s' hs' => hs sX ⟨sF, drawn, reach⟩ s' hs')

omit hCL hP hClean hDraws in
theorem arm_6 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 6 u) : CardCycle.FormRunOkAt real invF u (words 6) :=
  CardRegArm.regArm I hI hcanon _ IsaWitness.Forms.Impl.Forms.AddSubImm.Subs.data rfl u (words 6)
      (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult true true cmp246)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true cmp246) cmp246 (by
        decide +kernel)
    (SvebM1b.btiCases_shape _ _ _ cmp246 _ _ _ (subsImm_prog cmp246) real)
    (KitL1.addSubImm_hWel true true cmp246)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_7 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 7 u) : CardCycle.FormRunOkAt real invF u (words 7) := by
  exact KitBranch.bcondArm I hI hcanon hS4 H (words 7) (by decide +kernel) ⟨5#19, 1#4⟩
    (by decide +kernel) (fun sF sX drawn reach s' hs' => hs sX ⟨sF, drawn, reach⟩ s' hs')

omit hCL hP hClean hDraws in
theorem arm_8 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 8 u) : CardCycle.FormRunOkAt real invF u (words 8) := by
  exact KitBranch.bArm I hI hcanon hS4 H (words 8) (by decide +kernel)
    0x3f9263c#26
    (by decide +kernel)
    (fun sF sX drawn reach s' hs' => hs sX ⟨sF, drawn, reach⟩ s' hs')

omit hCL hP hClean hDraws in
theorem arm_9 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 9 u) : CardCycle.FormRunOkAt real invF u (words 9) :=
  CardRegArm.regArm I hI hcanon _ IsaWitness.Forms.Impl.Forms.AddressRelative.Adrp.data rfl u
      (words 9) (by decide +kernel) _ _ _
    (KitL1.addrRelW true adrpX8O)
    (IsaWitness.Forms.Impl.GprResult.footprint adrpX8O.Rd) adrpX8 (by decide +kernel)
    (SvebM1b.btiCases_shape _ _ _ adrpX8 _ _ _
      (KitL1.addrRel_prog true IsaWitness.Forms.Impl.Forms.AddressRelative.Adrp.operands
          adrpX8) real)
    (KitL1.addrRel_hWel true adrpX8O)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_10 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 10 u) : CardCycle.FormRunOkAt real invF u (words 10) :=
  KitL1.ubfmArm I hI hcanon u (words 10) (by decide +kernel) lsrX9 (by decide +kernel)
    (by decide +kernel) lsrX9_hm (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s'
        hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_11 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 11 u) : CardCycle.FormRunOkAt real invF u (words 11) :=
  KitL1.ubfmArm I hI hcanon u (words 11) (by decide +kernel) ubfxX10 (by decide +kernel)
    (by decide +kernel) ubfxX10_hm (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s'
        hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_12 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 12 u) : CardCycle.FormRunOkAt real invF u (words 12) := by
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 12) _ rfl (by decide +kernel) _ _ ks hc x12
    enc_12 64 64 false 8#5 8#5 3520#64 prog_12 hs.1

omit hCL hP hClean hDraws in
theorem arm_13 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 13 u) : CardCycle.FormRunOkAt real invF u (words 13) :=
  CardRegArm.regArm I hI hcanon _ Forms.LogicalShift.Orr.data rfl u (words 13) (by decide +kernel)
      _ _ _
    (Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (Forms.LogicalShift.Orr.operands movX1))
    (Forms.LogicalShift.footprint false (Forms.LogicalShift.Orr.operands movX1)) movX1 (by
        decide +kernel)
    (SvebM1b.btiCases_shape _ _ _ movX1 _ _ _ movX1_prog real)
    (KitL1.logical_hWel .LogicalOp_ORR false false (Forms.LogicalShift.Orr.operands movX1))
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_14 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 14 u) : CardCycle.FormRunOkAt real invF u (words 14) :=
  CardRegArm.regArm I hI hcanon _ Forms.LogicalImm.And.data rfl u (words 14) (by decide +kernel) _
      _ _
    (Forms.LogicalImm.resultRegs .LogicalOp_AND false 9#5 9#5 0x3ffffffff8#64)
    (Forms.LogicalImm.resultFootprint false 9#5) andX9 (by decide +kernel)
    (guardedCases_shape _ _ _ _ andX9 (by decide +kernel) _ _ _ andX9_prog real)
    (fun r => (KitL1.logicalImm_hW _ _ _ _ _ r).2.2)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H


end HM

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
