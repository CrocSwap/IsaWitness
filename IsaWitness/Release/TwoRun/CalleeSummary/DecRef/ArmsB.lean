/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.ArmsA
/-!
# `Release.TwoRun.CalleeSummary.DecRef.ArmsB`: progress arms of steps 23-45 and `harmAll`

As `ArmsA`; `harmAll`: every trace word at its site runs.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.TwoRun.CalleeSummary.DecRef
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open Alloc (invF raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false



open Push (subsImm_prog)
open IsaWitness.Forms.Impl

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
theorem arm_23 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 23 u) : CardCycle.FormRunOkAt real invF u (words 23) :=
  CardRegArm.regArm I hI hcanon _ Forms.LogicalImm.And.data rfl u (words 23) (by decide +kernel) _
      _ _
    (Forms.LogicalImm.resultRegs .LogicalOp_AND false 9#5 9#5 0x3ffffffff8#64)
    (Forms.LogicalImm.resultFootprint false 9#5) andX9 (by decide +kernel)
    (guardedCases_shape _ _ _ _ andX9 (by decide +kernel) _ _ _ andX9_prog real)
    (fun r => (KitL1.logicalImm_hW _ _ _ _ _ r).2.2)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_24 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 24 u) : CardCycle.FormRunOkAt real invF u (words 24) := by
  exact Step.KitLoadReg.regLoadArm I hI hcanon hS4 H (words 24)
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrReg.data rfl (by decide +kernel)
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrReg.D _ [] [4548, 4549, 4550] Step.ldrReg_cases
    ⟨1#1, 9#5, 3#3, 0#1, 8#5, 8#5⟩ (by decide +kernel) 64 64 false 8#5 8#5 9#5 _ 0
    (fun b => by rw [Step.ldrReg_D]; rfl) (by decide)
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hs.1

omit hCL hP hClean hDraws in
theorem arm_25 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 25 u) : CardCycle.FormRunOkAt real invF u (words 25) := by
  exact Step.KitLoadReg.regLoadArm I hI hcanon hS4 H (words 25)
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrReg.data rfl (by decide +kernel)
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrReg.D _ [] [4548, 4549, 4550] Step.ldrReg_cases
    ⟨1#1, 10#5, 3#3, 1#1, 8#5, 0#5⟩ (by decide +kernel) 64 64 false 8#5 0#5 10#5 _ 3
    (fun b => by rw [Step.ldrReg_D]; rfl) (by decide)
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hs.1

omit hCL hP hClean hDraws in
theorem arm_26 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 26 u) : CardCycle.FormRunOkAt real invF u (words 26) := by
  exact KitBranch.cbzArm I hI hcanon hS4 H (words 26) (by decide +kernel) ⟨1#1, 12#19, 0#5⟩
    (by decide +kernel) (fun sF sX drawn reach s' hs' => hs sX ⟨sF, drawn, reach⟩ s' hs')

omit hCL hP hClean hDraws in
theorem arm_27 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 27 u) : CardCycle.FormRunOkAt real invF u (words 27) := by
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 27) _ rfl (by decide +kernel) _ _ ks hc x27
    enc_27 64 64 false 0#5 8#5 0#64 prog_27 hs.1

omit hCL hP hClean hDraws in
theorem arm_28 (_hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 28 u) : CardCycle.FormRunOkAt real invF u (words 28) := by
  exact Step.mrsTpidr_arm I hI hS4 H (words 28) (by decide +kernel) 9#5 (by decide)
    (hs.1 _) hs.2

omit hCL hP hClean hDraws in
theorem arm_29 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 29 u) : CardCycle.FormRunOkAt real invF u (words 29) :=
  CardRegArm.regArm I hI hcanon _ IsaWitness.Forms.Impl.Forms.AddSubShift.Subs.data rfl u (words
      29) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult true true Push.cmpX8X9)
    (IsaWitness.Forms.Impl.Forms.AddSubShift.resultFootprint true Push.cmpX8X9) Push.cmpX8X9 (by
        decide +kernel)
    (SvebM1b.btiCases_shape _ _ _ Push.cmpX8X9 _ _ _ Push.cmpX8X9_prog real)
    (KitL1.addSub_hWel true true Push.cmpX8X9)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_30 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 30 u) : CardCycle.FormRunOkAt real invF u (words 30) := by
  exact KitBranch.bcondArm I hI hcanon hS4 H (words 30) (by decide +kernel) ⟨9#19, 1#4⟩
    (by decide +kernel) (fun sF sX drawn reach s' hs' => hs sX ⟨sF, drawn, reach⟩ s' hs')

omit hCL hP hClean hDraws in
theorem arm_31 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 31 u) : CardCycle.FormRunOkAt real invF u (words 31) := by
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 31) _ rfl (by decide +kernel) _ _ ks hc x31
    enc_31 64 64 false 0#5 8#5 24#64 prog_31 hs.1

omit hCL hP hClean hDraws in
theorem arm_32 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 32 u) : CardCycle.FormRunOkAt real invF u (words 32) := by
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 32) _ rfl (by decide +kernel) _ _ ks hc x32
    enc_32 32 32 false 0#5 9#5 16#64 prog_32 hs.1

omit hCL hP hClean hDraws in
theorem arm_33 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 33 u) : CardCycle.FormRunOkAt real invF u (words 33) := by
  obtain ⟨ks, hc⟩ := Push.cases_str
  exact LineCert.armStoreUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 33) _ rfl (by decide +kernel) _ _ ks hc x33
    enc_33 64 0#5 1#5 24#64 prog_33 hs

omit hCL hP hClean hDraws in
theorem arm_34 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 34 u) : CardCycle.FormRunOkAt real invF u (words 34) := by
  obtain ⟨ks, hc⟩ := Push.cases_str
  exact LineCert.armStoreUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 34) _ rfl (by decide +kernel) _ _ ks hc x34
    enc_34 64 1#5 8#5 0#64 prog_34 hs

omit hCL hP hClean hDraws in
theorem arm_35 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 35 u) : CardCycle.FormRunOkAt real invF u (words 35) :=
  CardRegArm.regArm I hI hcanon _ IsaWitness.Forms.Impl.Forms.AddSubImm.Subs.data rfl u (words 35)
      (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult true true subsW8)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true subsW8) subsW8 (by decide +kernel)
    (SvebM1b.btiCases_shape _ _ _ subsW8 _ _ _ (subsImm_prog subsW8) real)
    (KitL1.addSubImm_hWel true true subsW8)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_36 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 36 u) : CardCycle.FormRunOkAt real invF u (words 36) := by
  obtain ⟨ks, hc⟩ := Push.cases_str
  exact LineCert.armStoreUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 36) _ rfl (by decide +kernel) _ _ ks hc x36
    enc_36 32 0#5 8#5 16#64 prog_36 hs

omit hCL hP hClean hDraws in
theorem arm_37 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 37 u) : CardCycle.FormRunOkAt real invF u (words 37) := by
  exact KitBranch.bcondArm I hI hcanon hS4 H (words 37) (by decide +kernel) ⟨6#19, 0#4⟩
    (by decide +kernel) (fun sF sX drawn reach s' hs' => hs sX ⟨sF, drawn, reach⟩ s' hs')

omit hCL hP hClean hDraws in
theorem arm_38 (_hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 38 u) : CardCycle.FormRunOkAt real invF u (words 38) := by
  exact LineCert.armRet (I := I) (hI := hI) (inv := invF) H (words 38)
    (by decide +kernel) ⟨30#5⟩ (by decide +kernel) hs

omit hCL hP hClean hDraws in
theorem arm_39 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 39 u) : CardCycle.FormRunOkAt real invF u (words 39) :=
  CardRegArm.regArm I hI hcanon _ Forms.LogicalShift.Orr.data rfl u (words 39) (by decide +kernel)
      _ _ _
    (Forms.LogicalShift.writeResult .LogicalOp_ORR false false
      (Forms.LogicalShift.Orr.operands movX0))
    (Forms.LogicalShift.footprint false (Forms.LogicalShift.Orr.operands movX0)) movX0 (by
        decide +kernel)
    (SvebM1b.btiCases_shape _ _ _ movX0 _ _ _ movX0_prog real)
    (KitL1.logical_hWel .LogicalOp_ORR false false (Forms.LogicalShift.Orr.operands movX0))
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_40 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 40 u) : CardCycle.FormRunOkAt real invF u (words 40) := by
  exact KitBranch.cbzArm I hI hcanon hS4 H (words 40) (by decide +kernel) ⟨1#1, 0x7ffcf#19, 19#5⟩
    (by decide +kernel) (fun sF sX drawn reach s' hs' => hs sX ⟨sF, drawn, reach⟩ s' hs')

omit hCL hP hClean hDraws in
theorem arm_41 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 41 u) : CardCycle.FormRunOkAt real invF u (words 41) := by
  exact LineCert.armLdpB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 41) (by decide +kernel) x41 enc_41
    (by decide) (by decide +kernel) _ _ hs

omit hCL hP hClean hDraws in
theorem arm_42 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 42 u) : CardCycle.FormRunOkAt real invF u (words 42) := by
  exact LineCert.armLdpB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 42) (by decide +kernel) x42 enc_42
    (by decide) (by decide +kernel) _ _ hs

omit hCL hP hClean hDraws in
theorem arm_43 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 43 u) : CardCycle.FormRunOkAt real invF u (words 43) := by
  exact LineCert.armLdpB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 43) (by decide +kernel) x43 enc_43
    (by decide) (by decide +kernel) _ _ hs

omit hCL hP hClean hDraws in
theorem arm_44 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 44 u) : CardCycle.FormRunOkAt real invF u (words 44) := by
  exact LineCert.armLdpPost (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 44) (by decide +kernel) x44 enc_44
    (by decide) (by decide +kernel) (by decide +kernel) _ _ hs

omit hCL hP hClean hDraws in
theorem arm_45 (_hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 45 u) : CardCycle.FormRunOkAt real invF u (words 45) := by
  exact LineCert.armRet (I := I) (hI := hI) (inv := invF) H (words 45)
    (by decide +kernel) ⟨30#5⟩ (by decide +kernel) hs

omit hCL hP hClean hDraws in
/-- **Every trace word runs** (`harm`). -/
theorem harmAll (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (k : Nat) (hk : k < fastLen) (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor)
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site k u) : CardCycle.FormRunOkAt real invF u (words k) := by
  match k, hk with
  | 0, _ => exact arm_0 I hI hS4 hcanon H hs
  | 1, _ => exact arm_1 I hI hS4 hcanon H hs
  | 2, _ => exact arm_2 I hI hS4 hcanon H hs
  | 3, _ => exact arm_3 I hI hS4 hcanon H hs
  | 4, _ => exact arm_4 I hI hS4 hcanon H hs
  | 5, _ => exact arm_5 I hI hS4 hcanon H hs
  | 6, _ => exact arm_6 I hI hS4 hcanon H hs
  | 7, _ => exact arm_7 I hI hS4 hcanon H hs
  | 8, _ => exact arm_8 I hI hS4 hcanon H hs
  | 9, _ => exact arm_9 I hI hS4 hcanon H hs
  | 10, _ => exact arm_10 I hI hS4 hcanon H hs
  | 11, _ => exact arm_11 I hI hS4 hcanon H hs
  | 12, _ => exact arm_12 I hI hS4 hcanon H hs
  | 13, _ => exact arm_13 I hI hS4 hcanon H hs
  | 14, _ => exact arm_14 I hI hS4 hcanon H hs
  | 15, _ => exact arm_15 I hI hS4 hcanon H hs
  | 16, _ => exact arm_16 I hI hS4 hcanon H hs
  | 17, _ => exact arm_17 I hI hS4 hcanon H hs
  | 18, _ => exact arm_18 I hI hS4 hcanon H hs
  | 19, _ => exact arm_19 I hI hS4 hcanon H hs
  | 20, _ => exact arm_20 I hI hS4 hcanon H hs
  | 21, _ => exact arm_21 I hI hS4 hcanon H hs
  | 22, _ => exact arm_22 I hI hS4 hcanon H hs
  | 23, _ => exact arm_23 I hI hS4 hcanon H hs
  | 24, _ => exact arm_24 I hI hS4 hcanon H hs
  | 25, _ => exact arm_25 I hI hS4 hcanon H hs
  | 26, _ => exact arm_26 I hI hS4 hcanon H hs
  | 27, _ => exact arm_27 I hI hS4 hcanon H hs
  | 28, _ => exact arm_28 I hI hS4 hcanon H hs
  | 29, _ => exact arm_29 I hI hS4 hcanon H hs
  | 30, _ => exact arm_30 I hI hS4 hcanon H hs
  | 31, _ => exact arm_31 I hI hS4 hcanon H hs
  | 32, _ => exact arm_32 I hI hS4 hcanon H hs
  | 33, _ => exact arm_33 I hI hS4 hcanon H hs
  | 34, _ => exact arm_34 I hI hS4 hcanon H hs
  | 35, _ => exact arm_35 I hI hS4 hcanon H hs
  | 36, _ => exact arm_36 I hI hS4 hcanon H hs
  | 37, _ => exact arm_37 I hI hS4 hcanon H hs
  | 38, _ => exact arm_38 I hI hS4 hcanon H hs
  | 39, _ => exact arm_39 I hI hS4 hcanon H hs
  | 40, _ => exact arm_40 I hI hS4 hcanon H hs
  | 41, _ => exact arm_41 I hI hS4 hcanon H hs
  | 42, _ => exact arm_42 I hI hS4 hcanon H hs
  | 43, _ => exact arm_43 I hI hS4 hcanon H hs
  | 44, _ => exact arm_44 I hI hS4 hcanon H hs
  | 45, _ => exact arm_45 I hI hS4 hcanon H hs
  | k + 46, hk => simp only [fastLen] at hk; omega

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
