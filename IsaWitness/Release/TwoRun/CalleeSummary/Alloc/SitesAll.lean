/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.LoadSites
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.StoreSites
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.PairSites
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

open IsaWitness.Std.Translate
omit hCL hS4 hP hClean hDraws in
theorem tinv_mp {e : Ent} {s0 : State} {k : Nat} {s : State}
    (h : TInv I hI (real := real) invF words Site (MP e s0) k s) :
    s.regs._PC = e.pcAt k ∧ TInv I hI (real := real) invF words Site (Inv e s0) k s :=
  ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

theorem hSall (e : Ent) (hok : e.Ok) (hret : e.g0[30].toNat < 2 ^ 55) (s0 : State) (k : Nat)
    (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State)
    (hk : k + 1 < warmLen) (hT : TInv I hI (real := real) invF words Site (MP e s0) k s)
    (hc : UserCycle real invF s t) (B : Start real invF t c acc (words (k + 1)) sF)
    (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) : Site (k + 1) (seeReset t) := by
  obtain ⟨hpc, hT'⟩ := tinv_mp I hI hT
  have hI1 := (hMall I hI hCL hS4 hP hClean hDraws e hok s0 k s t hk hpc hT' hc).2
  match k, hk with
  | 0, _ => exact site_1 hCL hS4 e hok s0 t hI1 B hbt
  | 1, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 2) B.H hbt
  | 2, _ =>
    exact ⟨LineCert.siteReg_of (inv := invF) hS4 (words 3) B.H hbt, hI1.fgt⟩
  | 3, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 4) B.H hbt
  | 4, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 5) B.H hbt
  | 5, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 6) B.H hbt
  | 6, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 7) B.H hbt
  | 7, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 8) B.H hbt
  | 8, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 9) B.H hbt
  | 9, _ => exact site_10 hCL hS4 e hok s0 t hI1 B hbt
  | 10, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 11) B.H hbt
  | 11, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 12) B.H hbt
  | 12, _ => exact site_13 hCL hS4 e hok s0 t hI1 B hbt
  | 13, _ => exact site_14 hCL hS4 e hok s0 t hI1 B hbt
  | 14, _ => exact site_15 hCL hS4 e hok s0 t hI1 B hbt
  | 15, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 16) B.H hbt
  | 16, _ => exact site_17 hCL hS4 e hok s0 t hI1 B hbt
  | 17, _ => exact site_18 hCL hS4 e hok s0 t hI1 B hbt
  | 18, _ => exact site_19 hCL hS4 e hok s0 t hI1 B hbt
  | 19, _ => exact site_20 hCL hS4 e hok s0 t hI1 B hbt
  | 20, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 21) B.H hbt
  | 21, _ => exact site_22 hCL hS4 e hok s0 t hI1 B hbt
  | 22, _ => exact site_23 hCL hS4 e hok s0 t hI1 B hbt
  | 23, _ => exact site_24 hCL hS4 e hok s0 t hI1 B hbt
  | 24, _ => exact site_25 hCL hS4 e hok s0 t hI1 B hbt
  | 25, _ =>
    refine Step.siteRet_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 26) B.H hbt ?_
    show (t.regs.gpr[30]).toNat < 2 ^ 55
    rw [hI1.gpr, e.g26_30]
    exact hret
  | k + 26, hk => simp only [warmLen] at hk; omega

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
