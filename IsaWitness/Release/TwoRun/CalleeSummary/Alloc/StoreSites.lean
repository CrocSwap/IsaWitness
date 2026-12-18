/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Next
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.HS2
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
open Push (rdv rdv_eq ldVal bit55_of_lt spA_of)

omit hP hClean hDraws in
theorem site_1 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 1 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 1) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 1 (seeReset t) := by
  have al := hok.spAl
  have low := hok.spLo
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  have ha : KitLdpPost.baseVal 31#5 (seeReset t).regs + 16#64 = e.sp - 16#64 := by
    show t.regs.SP_EL0 + 16#64 = _
    rw [hI.sp]
    show e.sp - 32#64 + 16#64 = _
    bv_omega
  have hsp : ((seeReset t).regs.SP_EL0 !=
      ArmFull.Functions.Align_bits (seeReset t).regs.SP_EL0 16) = false := by
    apply spA_of
    show t.regs.SP_EL0.toNat % 16 = 0
    rw [hI.sp]
    show (e.sp - 32#64).toNat % 16 = 0
    bv_omega
  have hal : IsaWitness.Std.Mem.Store.isAligned
      (KitLdpPost.baseVal 31#5 (seeReset t).regs + 16#64) 8 = true := by
    rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    bv_omega
  have hl : (e.sp - 16#64).toNat + 8 ≤ 2 ^ 55 := by bv_omega
  refine Step.siteStoreUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words 1) _ 64 31#5 16#64 B.H hbt hI.rdd (fun _ => hsp) (fun i hi => ?_)
    (by rw [db]; exact hal) (by rw [db]; decide) ?_
  · unfold KitStore.storeVAB
    rw [ha]
    exact hI.wr (e.sp - 16#64, 8) (by simp [Ent.stores]) i (by rw [db] at hi; exact hi)
  · unfold KitStore.storeVAB
    rw [ha, db]
    exact hl

omit hP hClean hDraws in
theorem site_14 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 14 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 14) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 14 (seeReset t) := by
  have al := hok.tlsAl
  have low := hok.tlsLo
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  have ha : KitLdpPost.baseVal 10#5 (seeReset t).regs + 0#64 = e.tls + 32#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[10] + 0#64 = _
    rw [hI.gpr, e.g14_10, BitVec.add_zero]
  have hal : IsaWitness.Std.Mem.Store.isAligned
      (KitLdpPost.baseVal 10#5 (seeReset t).regs + 0#64) 8 = true := by
    rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    bv_omega
  have hl : (e.tls + 32#64).toNat + 8 ≤ 2 ^ 55 := by bv_omega
  refine Step.siteStoreUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words 14) _ 64 10#5 0#64 B.H hbt hI.rdd (fun h => absurd h (by decide)) (fun i hi => ?_)
    (by rw [db]; exact hal) (by rw [db]; decide) ?_
  · unfold KitStore.storeVAB
    rw [ha]
    exact hI.wr (e.tls + 32#64, 8) (by simp [Ent.stores]) i (by rw [db] at hi; exact hi)
  · unfold KitStore.storeVAB
    rw [ha, db]
    exact hl

omit hP hClean hDraws in
theorem site_19 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 19 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 19) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 19 (seeReset t) := by
  have al := hok.baseAl
  have low := hok.baseLo
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs + 0#64 = e.base := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] + 0#64 = _
    rw [hI.gpr, e.g19_0, BitVec.add_zero]
  have hal : IsaWitness.Std.Mem.Store.isAligned
      (KitLdpPost.baseVal 0#5 (seeReset t).regs + 0#64) 8 = true := by
    rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    exact al
  have hl : (e.base).toNat + 8 ≤ 2 ^ 55 := by exact low
  refine Step.siteStoreUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words 19) _ 64 0#5 0#64 B.H hbt hI.rdd (fun h => absurd h (by decide)) (fun i hi => ?_)
    (by rw [db]; exact hal) (by rw [db]; decide) ?_
  · unfold KitStore.storeVAB
    rw [ha]
    exact hI.wr (e.base, 8) (by simp [Ent.stores]) i (by rw [db] at hi; exact hi)
  · unfold KitStore.storeVAB
    rw [ha, db]
    exact hl

omit hP hClean hDraws in
theorem site_20 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 20 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 20) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 20 (seeReset t) := by
  have al := hok.pgAl
  have low := hok.pgLo
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  have ha : KitLdpPost.baseVal 9#5 (seeReset t).regs + 8#64 = e.pg + 8#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[9] + 8#64 = _
    rw [hI.gpr, e.g20_9]
  have hal : IsaWitness.Std.Mem.Store.isAligned
      (KitLdpPost.baseVal 9#5 (seeReset t).regs + 8#64) 8 = true := by
    rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    bv_omega
  have hl : (e.pg + 8#64).toNat + 8 ≤ 2 ^ 55 := by bv_omega
  refine Step.siteStoreUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words 20) _ 64 9#5 8#64 B.H hbt hI.rdd (fun h => absurd h (by decide)) (fun i hi => ?_)
    (by rw [db]; exact hal) (by rw [db]; decide) ?_
  · unfold KitStore.storeVAB
    rw [ha]
    exact hI.wr (e.pg + 8#64, 8) (by simp [Ent.stores]) i (by rw [db] at hi; exact hi)
  · unfold KitStore.storeVAB
    rw [ha, db]
    exact hl

omit hP hClean hDraws in
theorem site_22 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 22 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 22) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 22 (seeReset t) := by
  have al := hok.pgAl
  have low := hok.pgLo
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 32 = 4 := by decide
  have ha : KitLdpPost.baseVal 9#5 (seeReset t).regs + 16#64 = e.pg + 16#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[9] + 16#64 = _
    rw [hI.gpr, e.g22_9]
  have hal : IsaWitness.Std.Mem.Store.isAligned
      (KitLdpPost.baseVal 9#5 (seeReset t).regs + 16#64) 4 = true := by
    rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    bv_omega
  have hl : (e.pg + 16#64).toNat + 4 ≤ 2 ^ 55 := by bv_omega
  refine Step.siteStoreUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words 22) _ 32 9#5 16#64 B.H hbt hI.rdd (fun h => absurd h (by decide)) (fun i hi => ?_)
    (by rw [db]; exact hal) (by rw [db]; decide) ?_
  · unfold KitStore.storeVAB
    rw [ha]
    exact hI.wr (e.pg + 16#64, 4) (by simp [Ent.stores]) i (by rw [db] at hi; exact hi)
  · unfold KitStore.storeVAB
    rw [ha, db]
    exact hl

omit hP hClean hDraws in
theorem site_23 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 23 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 23) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 23 (seeReset t) := by
  have al := hok.baseAl
  have low := hok.baseLo
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 16 = 2 := by decide
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs + 4#64 = e.base + 4#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] + 4#64 = _
    rw [hI.gpr, e.g23_0]
  have hal : IsaWitness.Std.Mem.Store.isAligned
      (KitLdpPost.baseVal 0#5 (seeReset t).regs + 4#64) 2 = true := by
    rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    bv_omega
  have hl : (e.base + 4#64).toNat + 2 ≤ 2 ^ 55 := by bv_omega
  refine Step.siteStoreUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words 23) _ 16 0#5 4#64 B.H hbt hI.rdd (fun h => absurd h (by decide)) (fun i hi => ?_)
    (by rw [db]; exact hal) (by rw [db]; decide) ?_
  · unfold KitStore.storeVAB
    rw [ha]
    exact hI.wr (e.base + 4#64, 2) (by simp [Ent.stores]) i (by rw [db] at hi; exact hi)
  · unfold KitStore.storeVAB
    rw [ha, db]
    exact hl


end HM

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
