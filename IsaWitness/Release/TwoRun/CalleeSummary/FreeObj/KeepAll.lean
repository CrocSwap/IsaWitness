/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Saved
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.KeepReg
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.KeepMrs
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


theorem Saved.of_user {s t : State} (h : UserKeptV1 s.regs t.regs) : Saved s t :=
  ⟨h.1.2.2.2.2.2.2, h.2⟩

theorem Saved.trans {s t u : State} (h : Saved s t) (g : Saved t u) : Saved s u :=
  ⟨fun i => (g.1 i).trans (h.1 i), extraKept_trans h.2 g.2⟩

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

theorem savedAt (k : Nat) (hk : k < fastLen) (s t : State)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (cy : UserCycle real invF s t) : Saved s t := by
  have H0 := hR
  obtain ⟨c, acc, H, hcs, hWR, hRS, hf, hel, hs, -⟩ := H0
  have hend := kit_hend_of (w := words k) H hcs hWR hRS cy.1
  match k, hk with
  | 0, _ =>
    apply Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    obtain ⟨ks, hc⟩ := Push.cases_ldr
    exact Step.loadU_userV1B I hI hCL hS4 hP hClean hDraws H cy hel _ hf
      IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc x0
      enc_0 32 32 false 0#5 9#5 4#64 prog_0
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hs.1 hend
  | 1, _ =>
    exact lsrW8Keep I hI invF words Site hCL hS4 hP hClean hDraws
      1 rfl (fun _ h => h) s t hR cy
  | 2, _ =>
    exact cmp247Keep I hI invF words Site hCL hS4 hP hClean hDraws
      2 rfl (fun _ h => h) s t hR cy
  | 3, _ =>
    apply Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    exact KitBranch.bcond_userV1_K I hI hCL hS4 hP hClean hDraws H cy hel _ hf
      (by decide +kernel) ⟨17#19, 13#4⟩ (by decide +kernel) hs hend
  | 4, _ =>
    exact cmp245Keep I hI invF words Site hCL hS4 hP hClean hDraws
      4 rfl (fun _ h => h) s t hR cy
  | 5, _ =>
    apply Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    exact KitBranch.bcond_userV1_K I hI hCL hS4 hP hClean hDraws H cy hel _ hf
      (by decide +kernel) ⟨16#19, 0#4⟩ (by decide +kernel) hs hend
  | 6, _ =>
    exact cmp246Keep I hI invF words Site hCL hS4 hP hClean hDraws
      6 rfl (fun _ h => h) s t hR cy
  | 7, _ =>
    apply Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    exact KitBranch.bcond_userV1_K I hI hCL hS4 hP hClean hDraws H cy hel _ hf
      (by decide +kernel) ⟨5#19, 1#4⟩ (by decide +kernel) hs hend
  | 8, _ =>
    apply Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    exact KitBranch.b_userV1_K I hI hCL hS4 hP hClean hDraws H cy hel _ hf
      (by decide +kernel) 0x3f9263c#26 (by decide +kernel) hs hend
  | 9, _ =>
    exact adrpX8Keep I hI invF words Site hCL hS4 hP hClean hDraws
      9 rfl (fun _ h => h) s t hR cy
  | 10, _ =>
    exact lsrX9Keep I hI invF words Site hCL hS4 hP hClean hDraws
      10 rfl (fun _ h => h) s t hR cy
  | 11, _ =>
    exact ubfxX10Keep I hI invF words Site hCL hS4 hP hClean hDraws
      11 rfl (fun _ h => h) s t hR cy
  | 12, _ =>
    apply Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    obtain ⟨ks, hc⟩ := Push.cases_ldr
    exact Step.loadU_userV1B I hI hCL hS4 hP hClean hDraws H cy hel _ hf
      IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc x12
      enc_12 64 64 false 8#5 8#5 3520#64 prog_12
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hs.1 hend
  | 13, _ =>
    exact movX1Keep I hI invF words Site hCL hS4 hP hClean hDraws
      13 rfl (fun _ h => h) s t hR cy
  | 14, _ =>
    exact andX9Keep I hI invF words Site hCL hS4 hP hClean hDraws
      14 rfl (fun _ h => h) s t hR cy
  | 15, _ =>
    apply Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    exact Step.KitLoadReg.regLoad_userV1R I hI hCL hS4 hP hClean hDraws H cy hel _ hf
      IsaWitness.Forms.Impl.Forms.LoadStore.LdrReg.data rfl (by decide +kernel)
      IsaWitness.Forms.Impl.Forms.LoadStore.LdrReg.D _ [] [4548, 4549, 4550] Step.ldrReg_cases
      ⟨1#1, 9#5, 3#3, 0#1, 8#5, 8#5⟩ (Step.enc_f8696908.trans (by decide +kernel)) 64 64 false 8#5
      8#5 9#5 _ 0 (fun b => by rw [Step.ldrReg_D]; rfl) (by decide)
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hs.1 hend
  | 16, _ =>
    apply Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    exact Step.KitLoadReg.regLoad_userV1R I hI hCL hS4 hP hClean hDraws H cy hel _ hf
      IsaWitness.Forms.Impl.Forms.LoadStore.LdrReg.data rfl (by decide +kernel)
      IsaWitness.Forms.Impl.Forms.LoadStore.LdrReg.D _ [] [4548, 4549, 4550] Step.ldrReg_cases
      ⟨1#1, 10#5, 3#3, 1#1, 8#5, 0#5⟩ (Step.enc_f86a7900.trans (by decide +kernel)) 64 64 false 8#5
      0#5 10#5 _ 3 (fun b => by rw [Step.ldrReg_D]; rfl) (by decide)
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hs.1 hend
  | 17, _ =>
    apply Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    exact KitBranch.cbz_userV1_K I hI hCL hS4 hP hClean hDraws H cy hel _ hf
      (by decide +kernel) ⟨1#1, 12#19, 0#5⟩ (by decide +kernel) hs hend
  | 18, _ =>
    apply Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    obtain ⟨ks, hc⟩ := Push.cases_ldr
    exact Step.loadU_userV1B I hI hCL hS4 hP hClean hDraws H cy hel _ hf
      IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc x18
      enc_18 64 64 false 0#5 8#5 0#64 prog_18
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hs.1 hend
  | 19, _ =>
    apply Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    exact mrsUser I hI hCL hel hS4 H (words 19) (by decide +kernel) 9#5 (by decide)
      (hs.1 _) hs.2 cy hf hend
  | 20, _ =>
    exact Push.cmpX8X9Keep I hI invF words Site hCL hS4 hP hClean hDraws
      20 rfl (fun _ h => h) s t hR cy
  | 21, _ =>
    apply Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    exact KitBranch.bcond_userV1_K I hI hCL hS4 hP hClean hDraws H cy hel _ hf
      (by decide +kernel) ⟨9#19, 1#4⟩ (by decide +kernel) hs hend
  | 22, _ =>
    apply Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    obtain ⟨ks, hc⟩ := Push.cases_ldr
    exact Step.loadU_userV1B I hI hCL hS4 hP hClean hDraws H cy hel _ hf
      IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc x22
      enc_22 64 64 false 0#5 8#5 24#64 prog_22
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hs.1 hend
  | 23, _ =>
    apply Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    obtain ⟨ks, hc⟩ := Push.cases_ldr
    exact Step.loadU_userV1B I hI hCL hS4 hP hClean hDraws H cy hel _ hf
      IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc x23
      enc_23 32 32 false 0#5 9#5 16#64 prog_23
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hs.1 hend
  | 24, _ =>
    apply Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    obtain ⟨ks, hc⟩ := Push.cases_str
    exact Step.storeU_userV1_KB I hI hCL hS4 hP hClean hDraws H cy hel _ hf
      IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc x24
      enc_24 64 0#5 1#5 24#64 prog_24
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hs hend
  | 25, _ =>
    apply Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    obtain ⟨ks, hc⟩ := Push.cases_str
    exact Step.storeU_userV1_KB I hI hCL hS4 hP hClean hDraws H cy hel _ hf
      IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc x25
      enc_25 64 1#5 8#5 0#64 prog_25
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hs hend
  | 26, _ =>
    exact subsW8Keep I hI invF words Site hCL hS4 hP hClean hDraws
      26 rfl (fun _ h => h) s t hR cy
  | 27, _ =>
    apply Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    obtain ⟨ks, hc⟩ := Push.cases_str
    exact Step.storeU_userV1_KB I hI hCL hS4 hP hClean hDraws H cy hel _ hf
      IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc x27
      enc_27 32 0#5 8#5 16#64 prog_27
      IsaWitness.Release.Export.DrawsPure.pure_AccessDescriptor hs hend
  | 28, _ =>
    apply Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    exact KitBranch.bcond_userV1_K I hI hCL hS4 hP hClean hDraws H cy hel _ hf
      (by decide +kernel) ⟨6#19, 0#4⟩ (by decide +kernel) hs hend
  | 29, _ =>
    apply Saved.of_user
    change UserKeptV1 (seeReset s).regs t.regs
    exact ret_userV1_K I hI hCL hS4 hP hClean hDraws H cy (words 29) hf
      (by decide +kernel) ⟨30#5⟩ (by decide +kernel) hs.1 rfl hs.2 hel hend
  | k + 30, hk => simp only [fastLen] at hk; omega

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
