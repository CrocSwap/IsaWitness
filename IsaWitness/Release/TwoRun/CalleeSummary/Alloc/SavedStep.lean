/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.KeepAll
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.FrameFacts
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.SavedFrame
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.SavedMem0
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.SavedMem1
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.SavedMem2
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.SavedAdd
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.SavedShift
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.SavedMask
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


theorem savedAt (k : Nat) (hk : k < warmLen) (s t : State)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (cy : UserCycle real invF s t) : FreeObj.Saved s t := by
  obtain ⟨_, _, _, B⟩ := start_of_ready I hI invF words Site k s hR
  obtain ⟨c, acc, H, hcs, hWR, hRS, hf, hel, hs, -⟩ := id hR
  have hend := kit_hend_of (w := words k) H hcs hWR hRS cy.1
  match k, hk with
  | 0, _ => exact saved_of_avoids B zav_0 cy
  | 1, _ => exact saved_of_avoids B zav_1 cy
  | 2, _ => exact saved2 I hI hCL hS4 hP hClean hDraws s t hR cy
  | 3, _ =>
    apply FreeObj.Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    exact FreeObj.mrsUser I hI hCL hel hS4 H (words 3) (by decide +kernel) 8#5 (by decide)
      (hs.1 _) hs.2 cy hf hend
  | 4, _ => exact saved4 I hI hCL hS4 hP hClean hDraws s t hR cy
  | 5, _ => exact saved5 I hI hCL hS4 hP hClean hDraws s t hR cy
  | 6, _ => exact saved6 I hI hCL hS4 hP hClean hDraws s t hR cy
  | 7, _ => exact saved7 I hI hCL hS4 hP hClean hDraws s t hR cy
  | 8, _ => exact saved8 I hI hCL hS4 hP hClean hDraws s t hR cy
  | 9, _ => exact saved9 I hI hCL hS4 hP hClean hDraws s t hR cy
  | 10, _ => exact saved_of_avoids B zav_10 cy
  | 11, _ => exact saved11 I hI hCL hS4 hP hClean hDraws s t hR cy
  | 12, _ => exact saved12 I hI hCL hS4 hP hClean hDraws s t hR cy
  | 13, _ => exact saved_of_avoids B zav_13 cy
  | 14, _ => exact saved_of_avoids B zav_14 cy
  | 15, _ => exact saved_of_avoids B zav_15 cy
  | 16, _ =>
    apply FreeObj.Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    exact KitBranch.cbz_userV1_K I hI hCL hS4 hP hClean hDraws H cy hel _ hf
      (by decide +kernel) ⟨1#1, 11#19, 0#5⟩ (by decide +kernel) (hs _) hend
  | 17, _ => exact saved_of_avoids B zav_17 cy
  | 18, _ => exact saved_of_avoids B zav_18 cy
  | 19, _ => exact saved_of_avoids B zav_19 cy
  | 20, _ => exact saved_of_avoids B zav_20 cy
  | 21, _ => exact saved21 I hI hCL hS4 hP hClean hDraws s t hR cy
  | 22, _ => exact saved_of_avoids B zav_22 cy
  | 23, _ => exact saved_of_avoids B zav_23 cy
  | 24, _ => exact saved_of_avoids B zav_24 cy
  | 25, _ => exact saved_of_avoids B zav_25 cy
  | 26, _ =>
    apply FreeObj.Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    exact ret_userV1_K I hI hCL hS4 hP hClean hDraws H cy (words 26) hf
      (by decide +kernel) ⟨30#5⟩ (by decide +kernel) hs.1 rfl hs.2 hel hend
  | k + 27, hk => simp only [warmLen] at hk; omega

end HM
end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
end
