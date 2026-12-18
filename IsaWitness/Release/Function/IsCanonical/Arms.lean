/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Orr
public import IsaWitness.Release.Function.IsCanonical.Tst
public import IsaWitness.Release.Export.CardRegArm
public import IsaWitness.Release.Export.CardBranchArm
public import IsaWitness.Release.Export.KitL1Arm
public import IsaWitness.Release.Export.LineCert.Progress
/-!
# `Release.Function.IsCanonical.Arms`: the early exit's progress arms (D2496 Ph1)

`arm_k`: word `k` runs at its site (`CardCycle.FormRunOkAt`): `LineCert.armLdpB` at the four
`ldp`, `CardRegArm.regArm` at the `orr`/`mov`/`tst`, `KitBranch.bcondArm` at the `b.eq` and
`LineCert.armRet` at the `ret`. `harmAll` dispatches on the step.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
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
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

omit hCL hP hClean hDraws in
theorem arm_0 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 0 u) : CardCycle.FormRunOkAt real invF u (words 0) :=
  LineCert.armLdpB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 0) (by decide +kernel) x0 enc_0 (by decide)
    (by decide +kernel) _ _ hs

omit hCL hP hClean hDraws in
theorem arm_1 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 1 u) : CardCycle.FormRunOkAt real invF u (words 1) :=
  LineCert.armLdpB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 1) (by decide +kernel) x1 enc_1 (by decide)
    (by decide +kernel) _ _ hs

omit hCL hP hClean hDraws in
theorem arm_2 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 2 u) : CardCycle.FormRunOkAt real invF u (words 2) :=
  LineCert.armLdpB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 2) (by decide +kernel) x2 enc_2 (by decide)
    (by decide +kernel) _ _ hs

omit hCL hP hClean hDraws in
theorem arm_3 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 3 u) : CardCycle.FormRunOkAt real invF u (words 3) :=
  CardRegArm.regArm I hI hcanon _ IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl u (words 3)
      (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x3))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x3)) x3 enc_3
    (SvebM1b.btiCases_shape _ _ _ x3 _ _ _ x3_prog real)
    (KitL1.logical_hWel .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x3))
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_4 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 4 u) : CardCycle.FormRunOkAt real invF u (words 4) :=
  CardRegArm.regArm I hI hcanon _ IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl u (words 4)
      (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4)) x4 enc_4
    (SvebM1b.btiCases_shape _ _ _ x4 _ _ _ x4_prog real)
    (KitL1.logical_hWel .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4))
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_5 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 5 u) : CardCycle.FormRunOkAt real invF u (words 5) :=
  CardRegArm.regArm I hI hcanon _ IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl u (words 5)
      (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5)) x5 enc_5
    (SvebM1b.btiCases_shape _ _ _ x5 _ _ _ x5_prog real)
    (KitL1.logical_hWel .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5))
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_6 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 6 u) : CardCycle.FormRunOkAt real invF u (words 6) :=
  LineCert.armLdpB (I := I) (hI := hI) (inv := invF)
    (hS4 := hS4) hcanon H (words 6) (by decide +kernel) x6 enc_6 (by decide)
    (by decide +kernel) _ _ hs

omit hCL hP hClean hDraws in
theorem arm_7 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 7 u) : CardCycle.FormRunOkAt real invF u (words 7) :=
  CardRegArm.regArm I hI hcanon _ IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl u (words 7)
      (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x7))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x7)) x7 enc_7
    (SvebM1b.btiCases_shape _ _ _ x7 _ _ _ x7_prog real)
    (KitL1.logical_hWel .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x7))
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_8 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 8 u) : CardCycle.FormRunOkAt real invF u (words 8) :=
  CardRegArm.regArm I hI hcanon _ IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl u (words 8)
      (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x8))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x8)) x8 enc_8
    (SvebM1b.btiCases_shape _ _ _ x8 _ _ _ x8_prog real)
    (KitL1.logical_hWel .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x8))
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_9 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 9 u) : CardCycle.FormRunOkAt real invF u (words 9) :=
  CardRegArm.regArm I hI hcanon _ IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl u (words 9)
      (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x9))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x9)) x9 enc_9
    (SvebM1b.btiCases_shape _ _ _ x9 _ _ _ x9_prog real)
    (KitL1.logical_hWel .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x9))
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_10 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 10 u) : CardCycle.FormRunOkAt real invF u (words 10) :=
  CardRegArm.regArm I hI hcanon _ IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl u (words
      10) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x10))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x10)) x10 enc_10
    (SvebM1b.btiCases_shape _ _ _ x10 _ _ _ x10_prog real)
    (KitL1.logical_hWel .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x10))
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_11 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 11 u) : CardCycle.FormRunOkAt real invF u (words 11) :=
  CardRegArm.regArm I hI hcanon _ IsaWitness.Forms.Impl.Forms.LogicalImm.Ands.data rfl u (words 11)
      (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalImm.resultRegs .LogicalOp_AND true 31#5 16#5
        0xffffffff00000000#64)
    (IsaWitness.Forms.Impl.Forms.LogicalImm.resultFootprint true 31#5) x11 enc_11
    (guardedCases_shape _ _ _ _ x11 (by decide +kernel) _ _ _ tst_prog real)
    (KitL1.logicalImm_hWel _ _ _ _ _)
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_12 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 12 u) : CardCycle.FormRunOkAt real invF u (words 12) :=
  KitBranch.bcondArm I hI hcanon hS4 H (words 12) (by decide +kernel) x12 enc_12
    (fun sF sX drawn reach s' hs' => hs sX ⟨sF, drawn, reach⟩ s' hs')

omit hCL hP hClean hDraws in
theorem arm_13 (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 13 u) : CardCycle.FormRunOkAt real invF u (words 13) :=
  CardRegArm.regArm I hI hcanon _ IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl u (words
      13) (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x13))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x13)) x13 enc_13
    (SvebM1b.btiCases_shape _ _ _ x13 _ _ _ x13_prog real)
    (KitL1.logical_hWel .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x13))
    (fun sF sX drawn reach s' hs' => hs _ sX ⟨sF, drawn, reach⟩ s' hs') hS4 H

omit hCL hP hClean hDraws in
theorem arm_14 (_hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    {u : State} {c0 : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG (IsaWitness.Forms.Export.Inventory.canon I hI) invF u c0 acc)
    (hs : Site 14 u) : CardCycle.FormRunOkAt real invF u (words 14) :=
  LineCert.armRet (I := I) (hI := hI) (inv := invF) H (words 14) (by decide +kernel) x14 enc_14 hs

omit hCL hP hClean hDraws in
/-- **Every early-exit word runs** at its site (the progress arms). -/
theorem harmAll (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (k : Nat) (hk : k < exitLen) (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor)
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
  | k + 15, hk => simp only [exitLen] at hk; omega

end HM

end IsaWitness.Release.Function.IsCanonical
