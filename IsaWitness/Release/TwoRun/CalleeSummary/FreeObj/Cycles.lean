/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Branch
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.HMFlag
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.HMReg
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Loads
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.LoadsR
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Stores
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Tls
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



theorem pcAt_succ (e : Ent) (k : Nat) (hk : k + 1 < fastLen)
    (hi : pcOf (idx (k + 1)) = pcOf (idx k) + 4#64) :
    e.pcAt (k + 1) = e.pcAt k + 4#64 := by
  rw [pcAt_split e _ hk, pcAt_split e _ (by omega), hi, BitVec.add_assoc]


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
theorem hMall (e : Ent) (hok : e.Ok) (s0 : State) (k : Nat) (s t : State)
    (hk : k + 1 < fastLen) (hpc : s.regs._PC = e.pcAt k)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) k s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = e.pcAt (k + 1) ∧ Inv e s0 (k + 1) t := by
  match k, hk with
  | 0, _ =>
    obtain ⟨h1, h2⟩ := hM0 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 0 (by decide) (by decide +kernel)], h2⟩
  | 1, _ =>
    obtain ⟨h1, h2⟩ := hM1 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 1 (by decide) (by decide +kernel)], h2⟩
  | 2, _ =>
    obtain ⟨h1, h2⟩ := hM2 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 2 (by decide) (by decide +kernel)], h2⟩
  | 3, _ => exact hM3 I hI hCL hS4 hP hClean hDraws e hok s0 s t hpc hT hcyc
  | 4, _ =>
    obtain ⟨h1, h2⟩ := hM4 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 4 (by decide) (by decide +kernel)], h2⟩
  | 5, _ =>
    obtain ⟨h1, h2⟩ := hM5 I hI hCL hS4 hP hClean hDraws e hok s0 s t hpc hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 5 (by decide) (by decide +kernel)], h2⟩
  | 6, _ =>
    obtain ⟨h1, h2⟩ := hM6 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 6 (by decide) (by decide +kernel)], h2⟩
  | 7, _ => exact hM7 I hI hCL hS4 hP hClean hDraws e hok s0 s t hpc hT hcyc
  | 8, _ => exact hM8 I hI hCL hS4 hP hClean hDraws e hok s0 s t hpc hT hcyc
  | 9, _ =>
    obtain ⟨h1, h2⟩ := hM9 I hI hCL hS4 hP hClean hDraws e hok s0 s t hpc hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 9 (by decide) (by decide +kernel)], h2⟩
  | 10, _ =>
    obtain ⟨h1, h2⟩ := hM10 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 10 (by decide) (by decide +kernel)], h2⟩
  | 11, _ =>
    obtain ⟨h1, h2⟩ := hM11 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 11 (by decide) (by decide +kernel)], h2⟩
  | 12, _ =>
    obtain ⟨h1, h2⟩ := hM12 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 12 (by decide) (by decide +kernel)], h2⟩
  | 13, _ =>
    obtain ⟨h1, h2⟩ := hM13 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 13 (by decide) (by decide +kernel)], h2⟩
  | 14, _ =>
    obtain ⟨h1, h2⟩ := hM14 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 14 (by decide) (by decide +kernel)], h2⟩
  | 15, _ =>
    obtain ⟨h1, h2⟩ := hM15 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 15 (by decide) (by decide +kernel)], h2⟩
  | 16, _ =>
    obtain ⟨h1, h2⟩ := hM16 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 16 (by decide) (by decide +kernel)], h2⟩
  | 17, _ =>
    obtain ⟨h1, h2⟩ := hM17 I hI hCL hS4 hP hClean hDraws e hok s0 s t hpc hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 17 (by decide) (by decide +kernel)], h2⟩
  | 18, _ =>
    obtain ⟨h1, h2⟩ := hM18 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 18 (by decide) (by decide +kernel)], h2⟩
  | 19, _ =>
    obtain ⟨h1, h2⟩ := hM19 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 19 (by decide) (by decide +kernel)], h2⟩
  | 20, _ =>
    obtain ⟨h1, h2⟩ := hM20 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 20 (by decide) (by decide +kernel)], h2⟩
  | 21, _ =>
    obtain ⟨h1, h2⟩ := hM21 I hI hCL hS4 hP hClean hDraws e hok s0 s t hpc hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 21 (by decide) (by decide +kernel)], h2⟩
  | 22, _ =>
    obtain ⟨h1, h2⟩ := hM22 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 22 (by decide) (by decide +kernel)], h2⟩
  | 23, _ =>
    obtain ⟨h1, h2⟩ := hM23 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 23 (by decide) (by decide +kernel)], h2⟩
  | 24, _ =>
    obtain ⟨h1, h2⟩ := hM24 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 24 (by decide) (by decide +kernel)], h2⟩
  | 25, _ =>
    obtain ⟨h1, h2⟩ := hM25 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 25 (by decide) (by decide +kernel)], h2⟩
  | 26, _ =>
    obtain ⟨h1, h2⟩ := hM26 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 26 (by decide) (by decide +kernel)], h2⟩
  | 27, _ =>
    obtain ⟨h1, h2⟩ := hM27 I hI hCL hS4 hP hClean hDraws e hok s0 s t hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 27 (by decide) (by decide +kernel)], h2⟩
  | 28, _ =>
    obtain ⟨h1, h2⟩ := hM28 I hI hCL hS4 hP hClean hDraws e hok s0 s t hpc hT hcyc
    exact ⟨by rw [h1, hpc, pcAt_succ e 28 (by decide) (by decide +kernel)], h2⟩
  | k + 29, hk => simp only [fastLen] at hk; omega

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
