/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Cycles
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.MrsArm
public import IsaWitness.Release.Export.CardRegArm
public import IsaWitness.Release.Export.CardBranchArm
public import IsaWitness.Release.Export.KitL1Arm
public import IsaWitness.Release.Export.LineCert.Progress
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

omit hCL hP hClean hDraws in
theorem arm_0 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 0 u) : CardCycle.FormRunOkAt real invF u (words 0) := by
  exact LineCert.armStpPre (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 0) (by decide +kernel) x0 enc_0
    (by decide) (by decide +kernel) hs

omit hCL hP hClean hDraws in
theorem arm_1 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 1 u) : CardCycle.FormRunOkAt real invF u (words 1) := by
  obtain ⟨ks, hc⟩ := Push.cases_str
  exact LineCert.armStoreUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 1) _ rfl (by decide +kernel) _ _ ks hc x1
    enc_1 64 31#5 19#5 16#64 prog_1 hs

omit hCL hP hClean hDraws in
theorem arm_2 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 2 u) : CardCycle.FormRunOkAt real invF u (words 2) :=
  CardRegArm.regArm I hI hcanon _
    Forms.Impl.Forms.AddSubImm.Add.data rfl u (words 2)
    (by decide +kernel) _ _ _
    (Forms.Impl.Forms.AddSubImm.writeResult false false Push.movX29)
    (Forms.Impl.Forms.AddSubImm.resultFootprint false Push.movX29)
    Push.movX29 Push.encode_movX29
    (SvebM1b.btiCases_shape _ _ _ Push.movX29 _ _ _ (CardW11.addImm_prog Push.movX29) real)
    (KitL1.addSubImm_hWel false false Push.movX29)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_3 (_hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 3 u) : CardCycle.FormRunOkAt real invF u (words 3) := by
  exact Step.mrsTpidr_arm I hI hS4 H (words 3) (by decide +kernel) 8#5 (by decide)
    (hs.1 _) hs.2

omit hCL hP hClean hDraws in
theorem arm_4 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 4 u) : CardCycle.FormRunOkAt real invF u (words 4) :=
  CardRegArm.regArm I hI hcanon _
    Forms.Impl.Forms.LogicalShift.Orr.data rfl u (words 4)
    (by decide +kernel) _ _ _
    (Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (Forms.Impl.Forms.LogicalShift.Orr.operands x4))
    (Forms.Impl.Forms.LogicalShift.footprint false
      (Forms.Impl.Forms.LogicalShift.Orr.operands x4))
    x4 enc_4
    (SvebM1b.btiCases_shape _ _ _ x4 _ _ _ (x4_prog) real)
    (KitL1.logical_hWel .LogicalOp_ORR false false
      (Forms.Impl.Forms.LogicalShift.Orr.operands x4))
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_5 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 5 u) : CardCycle.FormRunOkAt real invF u (words 5) :=
  CardRegArm.regArm I hI hcanon _
    Forms.Impl.Forms.LogicalShift.Orr.data rfl u (words 5)
    (by decide +kernel) _ _ _
    (Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (Forms.Impl.Forms.LogicalShift.Orr.operands x5))
    (Forms.Impl.Forms.LogicalShift.footprint false
      (Forms.Impl.Forms.LogicalShift.Orr.operands x5))
    x5 enc_5
    (SvebM1b.btiCases_shape _ _ _ x5 _ _ _ (x5_prog) real)
    (KitL1.logical_hWel .LogicalOp_ORR false false
      (Forms.Impl.Forms.LogicalShift.Orr.operands x5))
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_6 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 6 u) : CardCycle.FormRunOkAt real invF u (words 6) :=
  CardRegArm.regArm I hI hcanon _
    Forms.Impl.Forms.AddSubImm.Add.data rfl u (words 6)
    (by decide +kernel) _ _ _
    (Forms.Impl.Forms.AddSubImm.writeResult false false x6)
    (Forms.Impl.Forms.AddSubImm.resultFootprint false x6)
    x6 enc_6
    (SvebM1b.btiCases_shape _ _ _ x6 _ _ _ (CardW11.addImm_prog x6) real)
    (KitL1.addSubImm_hWel false false x6)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_7 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 7 u) : CardCycle.FormRunOkAt real invF u (words 7) :=
  CardRegArm.regArm I hI hcanon _
    Forms.Impl.Forms.AddSubImm.Add.data rfl u (words 7)
    (by decide +kernel) _ _ _
    (Forms.Impl.Forms.AddSubImm.writeResult false false x7)
    (Forms.Impl.Forms.AddSubImm.resultFootprint false x7)
    x7 enc_7
    (SvebM1b.btiCases_shape _ _ _ x7 _ _ _ (CardW11.addImm_prog x7) real)
    (KitL1.addSubImm_hWel false false x7)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_8 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 8 u) : CardCycle.FormRunOkAt real invF u (words 8) :=
  CardRegArm.regArm I hI hcanon _
    Forms.Impl.Forms.AddSubImm.Add.data rfl u (words 8)
    (by decide +kernel) _ _ _
    (Forms.Impl.Forms.AddSubImm.writeResult false false x8)
    (Forms.Impl.Forms.AddSubImm.resultFootprint false x8)
    x8 enc_8
    (SvebM1b.btiCases_shape _ _ _ x8 _ _ _ (CardW11.addImm_prog x8) real)
    (KitL1.addSubImm_hWel false false x8)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_9 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 9 u) : CardCycle.FormRunOkAt real invF u (words 9) :=
  CardRegArm.regArm I hI hcanon _
    Forms.Impl.Forms.LogicalImm.And.data rfl u (words 9)
    (by decide +kernel) _ _ _
    (Forms.Impl.Forms.LogicalImm.resultRegs .LogicalOp_AND false 9#5 9#5 0x1fffffff8#64)
    (Forms.Impl.Forms.LogicalImm.resultFootprint false 9#5) x9 enc_9
    (guardedCases_shape _ _ _ _ x9 (by decide +kernel) _ _ _ mask_prog real)
    (KitL1.logicalImm_hWel _ _ _ _ _)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_10 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 10 u) : CardCycle.FormRunOkAt real invF u (words 10) := by
  exact LineCert.armLdpB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 10) (by decide +kernel) x10 enc_10 (by decide)
    (by decide +kernel) _ _ hs

omit hCL hP hClean hDraws in
theorem arm_11 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 11 u) : CardCycle.FormRunOkAt real invF u (words 11) :=
  CardRegArm.regArm I hI hcanon _
    Forms.Impl.Forms.AddSubShift.Add.data rfl u (words 11)
    (by decide +kernel) _ _ _
    (Forms.Impl.Forms.AddSubShift.writeResult false false x11)
    (Forms.Impl.Forms.AddSubShift.resultFootprint false x11)
    x11 enc_11
    (SvebM1b.btiCases_shape _ _ _ x11 _ _ _ (x11_prog) real)
    (KitL1.addSub_hWel false false x11)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_12 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 12 u) : CardCycle.FormRunOkAt real invF u (words 12) :=
  CardRegArm.regArm I hI hcanon _
    Forms.Impl.Forms.AddSubImm.Add.data rfl u (words 12)
    (by decide +kernel) _ _ _
    (Forms.Impl.Forms.AddSubImm.writeResult false false x12)
    (Forms.Impl.Forms.AddSubImm.resultFootprint false x12)
    x12 enc_12
    (SvebM1b.btiCases_shape _ _ _ x12 _ _ _ (CardW11.addImm_prog x12) real)
    (KitL1.addSubImm_hWel false false x12)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H


end HM

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
