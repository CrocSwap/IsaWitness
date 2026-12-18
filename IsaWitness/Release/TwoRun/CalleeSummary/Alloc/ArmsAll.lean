/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Arms
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.ArmsTail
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
/-- **Every warm word runs** (`harm`). -/
theorem harmAll (hcanon : ∀ f W, invF f = some W →
      (IsaWitness.Forms.Export.Inventory.canon I hI) f = some W)
    (k : Nat) (hk : k < warmLen) (u : State) (c0 : Translate.Cfg) (acc : AccessDescriptor)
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
  | k + 27, hk => simp only [warmLen] at hk; omega

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
