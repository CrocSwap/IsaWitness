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
theorem arm_13 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 13 u) : CardCycle.FormRunOkAt real invF u (words 13) := by
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 13) _ rfl (by decide +kernel) _ _ ks hc x13
    enc_13 64 64 false 9#5 9#5 280#64 prog_13 hs.1

omit hCL hP hClean hDraws in
theorem arm_14 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 14 u) : CardCycle.FormRunOkAt real invF u (words 14) := by
  obtain ⟨ks, hc⟩ := Push.cases_str
  exact LineCert.armStoreUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 14) _ rfl (by decide +kernel) _ _ ks hc x14
    enc_14 64 10#5 11#5 0#64 prog_14 hs

omit hCL hP hClean hDraws in
theorem arm_15 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 15 u) : CardCycle.FormRunOkAt real invF u (words 15) := by
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 15) _ rfl (by decide +kernel) _ _ ks hc x15
    enc_15 64 64 false 9#5 0#5 8#64 prog_15 hs.1

omit hCL hP hClean hDraws in
theorem arm_16 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 16 u) : CardCycle.FormRunOkAt real invF u (words 16) := by
  exact KitBranch.cbzArm I hI hcanon hS4 H (words 16) (by decide +kernel) x16 enc_16
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs')

omit hCL hP hClean hDraws in
theorem arm_17 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 17 u) : CardCycle.FormRunOkAt real invF u (words 17) := by
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 17) _ rfl (by decide +kernel) _ _ ks hc x17
    enc_17 64 64 false 0#5 8#5 0#64 prog_17 hs.1

omit hCL hP hClean hDraws in
theorem arm_18 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 18 u) : CardCycle.FormRunOkAt real invF u (words 18) := by
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 18) _ rfl (by decide +kernel) _ _ ks hc x18
    enc_18 32 32 false 9#5 10#5 16#64 prog_18 hs.1

omit hCL hP hClean hDraws in
theorem arm_19 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 19 u) : CardCycle.FormRunOkAt real invF u (words 19) := by
  obtain ⟨ks, hc⟩ := Push.cases_str
  exact LineCert.armStoreUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 19) _ rfl (by decide +kernel) _ _ ks hc x19
    enc_19 64 0#5 31#5 0#64 prog_19 hs

omit hCL hP hClean hDraws in
theorem arm_20 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 20 u) : CardCycle.FormRunOkAt real invF u (words 20) := by
  obtain ⟨ks, hc⟩ := Push.cases_str
  exact LineCert.armStoreUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 20) _ rfl (by decide +kernel) _ _ ks hc x20
    enc_20 64 9#5 8#5 8#64 prog_20 hs

omit hCL hP hClean hDraws in
theorem arm_21 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 21 u) : CardCycle.FormRunOkAt real invF u (words 21) :=
  CardRegArm.regArm I hI hcanon _
    Forms.Impl.Forms.AddSubImm.Add.data rfl u (words 21)
    (by decide +kernel) _ _ _
    (Forms.Impl.Forms.AddSubImm.writeResult false false x21)
    (Forms.Impl.Forms.AddSubImm.resultFootprint false x21)
    x21 enc_21
    (SvebM1b.btiCases_shape _ _ _ x21 _ _ _ (CardW11.addImm_prog x21) real)
    (KitL1.addSubImm_hWel false false x21)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_22 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 22 u) : CardCycle.FormRunOkAt real invF u (words 22) := by
  obtain ⟨ks, hc⟩ := Push.cases_str
  exact LineCert.armStoreUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 22) _ rfl (by decide +kernel) _ _ ks hc x22
    enc_22 32 9#5 8#5 16#64 prog_22 hs

omit hCL hP hClean hDraws in
theorem arm_23 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 23 u) : CardCycle.FormRunOkAt real invF u (words 23) := by
  obtain ⟨ks, hc⟩ := cases_strh
  exact LineCert.armStoreUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 23) _ rfl (by decide +kernel) _ _ ks hc x23
    enc_23 16 0#5 19#5 4#64 prog_23 hs

omit hCL hP hClean hDraws in
theorem arm_24 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 24 u) : CardCycle.FormRunOkAt real invF u (words 24) := by
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 24) _ rfl (by decide +kernel) _ _ ks hc x24
    enc_24 64 64 false 31#5 19#5 16#64 prog_24 hs.1

omit hCL hP hClean hDraws in
theorem arm_25 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 25 u) : CardCycle.FormRunOkAt real invF u (words 25) := by
  exact LineCert.armLdpPost (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 25) (by decide +kernel) x25 enc_25
    (by decide) (by decide +kernel) (by decide +kernel) _ _ hs

omit hCL hP hClean hDraws in
theorem arm_26 (_hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 26 u) : CardCycle.FormRunOkAt real invF u (words 26) := by
  exact LineCert.armRet (I := I) (hI := hI) (inv := invF) H (words 26)
    (by decide +kernel) x26 enc_26 hs


end HM

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
