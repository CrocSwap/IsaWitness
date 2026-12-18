/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.SitesM
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.FrameFacts
/-!
# `Release.TwoRun.CalleeSummary.DecRef.SitesAll`: every next site (D2309 C3)

`hSall`: after step `k` (`hMall`), the word `k + 1`'s site holds at the next state, from
`BTYPE = 0` (branch and register words), `SitesM` (memory words), the `mrs` FGT fact (28) and a
low `X30` (the `ret`s at 38, 45).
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
open IsaWitness.Std.Translate
omit hCL hS4 hP hClean hDraws in
theorem tinv_mp {e : Ent} {s0 : State} {k : Nat} {s : State}
    (h : TInv I hI (real := real) invF words Site (MP e s0) k s) :
    s.regs._PC = e.pcAt k ∧ TInv I hI (real := real) invF words Site (Inv e s0) k s :=
  ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

theorem hSall (e : Ent) (hok : e.Ok) (hret : e.g0[30].toNat < 2 ^ 55) (s0 : State) (k : Nat)
    (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State)
    (hk : k + 1 < fastLen) (hT : TInv I hI (real := real) invF words Site (MP e s0) k s)
    (hc : UserCycle real invF s t) (B : Start real invF t c acc (words (k + 1)) sF)
    (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) : Site (k + 1) (seeReset t) := by
  obtain ⟨hpc, hT'⟩ := tinv_mp I hI hT
  have hI1 := (hMall I hI hCL hS4 hP hClean hDraws e hok s0 k s t hk hpc hT' hc).2
  match k, hk with
  | 0, _ =>
    exact site_1 hCL hS4 e hok s0 t hI1 B hbt
  | 1, _ =>
    exact site_2 hCL hS4 e hok s0 t hI1 B hbt
  | 2, _ =>
    exact site_3 hCL hS4 e hok s0 t hI1 B hbt
  | 3, _ =>
    exact LineCert.siteReg_of (inv := invF) hS4 (words 4) B.H hbt
  | 4, _ =>
    exact site_5 hCL hS4 e hok s0 t hI1 B hbt
  | 5, _ =>
    exact LineCert.siteReg_of (inv := invF) hS4 (words 6) B.H hbt
  | 6, _ =>
    exact Step.siteBcond_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 7) B.H hbt
  | 7, _ =>
    exact LineCert.siteReg_of (inv := invF) hS4 (words 8) B.H hbt
  | 8, _ =>
    exact LineCert.siteReg_of (inv := invF) hS4 (words 9) B.H hbt
  | 9, _ =>
    exact site_10 hCL hS4 e hok s0 t hI1 B hbt
  | 10, _ =>
    exact LineCert.siteReg_of (inv := invF) hS4 (words 11) B.H hbt
  | 11, _ =>
    exact LineCert.siteReg_of (inv := invF) hS4 (words 12) B.H hbt
  | 12, _ =>
    exact Step.siteBcond_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 13) B.H hbt
  | 13, _ =>
    exact LineCert.siteReg_of (inv := invF) hS4 (words 14) B.H hbt
  | 14, _ =>
    exact LineCert.siteReg_of (inv := invF) hS4 (words 15) B.H hbt
  | 15, _ =>
    exact Step.siteCbz_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 16) B.H hbt
  | 16, _ =>
    exact Step.siteBl_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 17) B.H hbt
  | 17, _ =>
    exact LineCert.siteReg_of (inv := invF) hS4 (words 18) B.H hbt
  | 18, _ =>
    exact LineCert.siteReg_of (inv := invF) hS4 (words 19) B.H hbt
  | 19, _ =>
    exact LineCert.siteReg_of (inv := invF) hS4 (words 20) B.H hbt
  | 20, _ =>
    exact site_21 hCL hS4 e hok s0 t hI1 B hbt
  | 21, _ =>
    exact LineCert.siteReg_of (inv := invF) hS4 (words 22) B.H hbt
  | 22, _ =>
    exact LineCert.siteReg_of (inv := invF) hS4 (words 23) B.H hbt
  | 23, _ =>
    exact site_24 hCL hS4 e hok s0 t hI1 B hbt
  | 24, _ =>
    exact site_25 hCL hS4 e hok s0 t hI1 B hbt
  | 25, _ =>
    exact Step.siteCbz_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 26) B.H hbt
  | 26, _ =>
    exact site_27 hCL hS4 e hok s0 t hI1 B hbt
  | 27, _ =>
    exact ⟨LineCert.siteReg_of (inv := invF) hS4 (words 28) B.H hbt, hI1.fgt⟩
  | 28, _ =>
    exact LineCert.siteReg_of (inv := invF) hS4 (words 29) B.H hbt
  | 29, _ =>
    exact Step.siteBcond_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 30) B.H hbt
  | 30, _ =>
    exact site_31 hCL hS4 e hok s0 t hI1 B hbt
  | 31, _ =>
    exact site_32 hCL hS4 e hok s0 t hI1 B hbt
  | 32, _ =>
    exact site_33 hCL hS4 e hok s0 t hI1 B hbt
  | 33, _ =>
    exact site_34 hCL hS4 e hok s0 t hI1 B hbt
  | 34, _ =>
    exact LineCert.siteReg_of (inv := invF) hS4 (words 35) B.H hbt
  | 35, _ =>
    exact site_36 hCL hS4 e hok s0 t hI1 B hbt
  | 36, _ =>
    exact Step.siteBcond_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 37) B.H hbt
  | 37, _ =>
    refine Step.siteRet_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 38) B.H hbt ?_
    show (t.regs.gpr[30]).toNat < 2 ^ 55
    rw [hI1.gpr, e.g38_30, show retMf = 0x2bffb0#64 by decide]
    have := hok.bLo
    bv_omega
  | 38, _ =>
    exact LineCert.siteReg_of (inv := invF) hS4 (words 39) B.H hbt
  | 39, _ =>
    exact Step.siteCbz_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 40) B.H hbt
  | 40, _ =>
    exact site_41 hCL hS4 e hok s0 t hI1 B hbt
  | 41, _ =>
    exact site_42 hCL hS4 e hok s0 t hI1 B hbt
  | 42, _ =>
    exact site_43 hCL hS4 e hok s0 t hI1 B hbt
  | 43, _ =>
    exact site_44 hCL hS4 e hok s0 t hI1 B hbt
  | 44, _ =>
    refine Step.siteRet_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 45) B.H hbt ?_
    show (t.regs.gpr[30]).toNat < 2 ^ 55
    rw [hI1.gpr, e.g45_30]
    exact hret
  | k + 45, hk => simp only [fastLen] at hk; omega

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
