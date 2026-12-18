/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.ArmsA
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

open DecRef (subsW8)
omit hCL hP hClean hDraws in
theorem arm_15 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 15 u) : CardCycle.FormRunOkAt real invF u (words 15) := by
  exact Step.KitLoadReg.regLoadArm I hI hcanon hS4 H (words 15)
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrReg.data rfl (by decide +kernel)
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrReg.D _ [] [4548, 4549, 4550] Step.ldrReg_cases
    ⟨1#1, 9#5, 3#3, 0#1, 8#5, 8#5⟩ (by decide +kernel) 64 64 false 8#5 8#5 9#5 _ 0
    (fun b => by rw [Step.ldrReg_D]; rfl) (by decide)
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hs.1

omit hCL hP hClean hDraws in
theorem arm_16 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 16 u) : CardCycle.FormRunOkAt real invF u (words 16) := by
  exact Step.KitLoadReg.regLoadArm I hI hcanon hS4 H (words 16)
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrReg.data rfl (by decide +kernel)
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrReg.D _ [] [4548, 4549, 4550] Step.ldrReg_cases
    ⟨1#1, 10#5, 3#3, 1#1, 8#5, 0#5⟩ (by decide +kernel) 64 64 false 8#5 0#5 10#5 _ 3
    (fun b => by rw [Step.ldrReg_D]; rfl) (by decide)
    IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hs.1

omit hCL hP hClean hDraws in
theorem arm_17 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 17 u) : CardCycle.FormRunOkAt real invF u (words 17) := by
  exact KitBranch.cbzArm I hI hcanon hS4 H (words 17) (by decide +kernel) ⟨1#1, 12#19, 0#5⟩
    (by decide +kernel) (fun sF sX drawn reach s' hs' => hs sX ⟨sF, drawn, reach⟩ s' hs')

omit hCL hP hClean hDraws in
theorem arm_18 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 18 u) : CardCycle.FormRunOkAt real invF u (words 18) := by
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 18) _ rfl (by decide +kernel) _ _ ks hc x18
    enc_18 64 64 false 0#5 8#5 0#64 prog_18 hs.1

omit hCL hP hClean hDraws in
theorem arm_19 (_hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 19 u) : CardCycle.FormRunOkAt real invF u (words 19) := by
  exact Step.mrsTpidr_arm I hI hS4 H (words 19) (by decide +kernel) 9#5 (by decide)
    (hs.1 _) hs.2

omit hCL hP hClean hDraws in
theorem arm_20 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 20 u) : CardCycle.FormRunOkAt real invF u (words 20) :=
  CardRegArm.regArm I hI hcanon _ IsaWitness.Forms.Impl.Forms.AddSubShift.Subs.data rfl u (words
      20) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult true true Push.cmpX8X9)
    (IsaWitness.Forms.Impl.Forms.AddSubShift.resultFootprint true Push.cmpX8X9) Push.cmpX8X9 (by
        decide +kernel)
    (SvebM1b.btiCases_shape _ _ _ Push.cmpX8X9 _ _ _ Push.cmpX8X9_prog real)
    (KitL1.addSub_hWel true true Push.cmpX8X9)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_21 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 21 u) : CardCycle.FormRunOkAt real invF u (words 21) := by
  exact KitBranch.bcondArm I hI hcanon hS4 H (words 21) (by decide +kernel) ⟨9#19, 1#4⟩
    (by decide +kernel) (fun sF sX drawn reach s' hs' => hs sX ⟨sF, drawn, reach⟩ s' hs')

omit hCL hP hClean hDraws in
theorem arm_22 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 22 u) : CardCycle.FormRunOkAt real invF u (words 22) := by
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 22) _ rfl (by decide +kernel) _ _ ks hc x22
    enc_22 64 64 false 0#5 8#5 24#64 prog_22 hs.1

omit hCL hP hClean hDraws in
theorem arm_23 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 23 u) : CardCycle.FormRunOkAt real invF u (words 23) := by
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact LineCert.armLoadUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 23) _ rfl (by decide +kernel) _ _ ks hc x23
    enc_23 32 32 false 0#5 9#5 16#64 prog_23 hs.1

omit hCL hP hClean hDraws in
theorem arm_24 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 24 u) : CardCycle.FormRunOkAt real invF u (words 24) := by
  obtain ⟨ks, hc⟩ := Push.cases_str
  exact LineCert.armStoreUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 24) _ rfl (by decide +kernel) _ _ ks hc x24
    enc_24 64 0#5 1#5 24#64 prog_24 hs

omit hCL hP hClean hDraws in
theorem arm_25 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 25 u) : CardCycle.FormRunOkAt real invF u (words 25) := by
  obtain ⟨ks, hc⟩ := Push.cases_str
  exact LineCert.armStoreUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 25) _ rfl (by decide +kernel) _ _ ks hc x25
    enc_25 64 1#5 8#5 0#64 prog_25 hs

omit hCL hP hClean hDraws in
theorem arm_26 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 26 u) : CardCycle.FormRunOkAt real invF u (words 26) :=
  CardRegArm.regArm I hI hcanon _ IsaWitness.Forms.Impl.Forms.AddSubImm.Subs.data rfl u (words 26)
      (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult true true subsW8)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true subsW8) subsW8 (by decide +kernel)
    (SvebM1b.btiCases_shape _ _ _ subsW8 _ _ _ (subsImm_prog subsW8) real)
    (KitL1.addSubImm_hWel true true subsW8)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_27 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 27 u) : CardCycle.FormRunOkAt real invF u (words 27) := by
  obtain ⟨ks, hc⟩ := Push.cases_str
  exact LineCert.armStoreUB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 27) _ rfl (by decide +kernel) _ _ ks hc x27
    enc_27 32 0#5 8#5 16#64 prog_27 hs

omit hCL hP hClean hDraws in
theorem arm_28 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 28 u) : CardCycle.FormRunOkAt real invF u (words 28) := by
  exact KitBranch.bcondArm I hI hcanon hS4 H (words 28) (by decide +kernel) ⟨6#19, 0#4⟩
    (by decide +kernel) (fun sF sX drawn reach s' hs' => hs sX ⟨sF, drawn, reach⟩ s' hs')

omit hCL hP hClean hDraws in
theorem arm_29 (_hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 29 u) : CardCycle.FormRunOkAt real invF u (words 29) := by
  exact LineCert.armRet (I := I) (hI := hI) (inv := invF) H (words 29)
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
  | k + 30, hk => simp only [fastLen] at hk; omega

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
