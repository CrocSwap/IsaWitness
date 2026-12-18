/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.SegB.Next
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.SiteStpHalf
public import IsaWitness.Release.Export.LineCert.LdstUViewN
public import IsaWitness.Release.Export.KitLoadVal
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.HS2
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.HM4
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Sites2
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.SitesC3
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical.SegB
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false


open Push (ldVal rdv_eq)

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

omit hP hClean hDraws in
theorem site_2 (e : Ent) (hok : e.Ok) (al : e.blk.toNat % 8 = 0)
    (s0 s : State) (hInv : Inv e s0 2 s)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF s c acc (words 2) sF) (hbt : (seeReset s).regs.PSTATE.BTYPE = 0#2) :
    Site 2 (seeReset s) := by
  obtain ⟨ha, hr⟩ := loadFacts2 e hok s0 s hInv
  have low := hok.blkLo
  have hal : IsaWitness.Std.Mem.Store.isAligned
      (KitLdpPost.baseVal 0#5 (seeReset s).regs + 4#64) 2 = true := by
    rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hl : (e.blk + 4#64).toNat + 2 ≤ 2 ^ 55 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hm : ((e.blk + 4#64), 2) ∈ e.loads :=
    List.Mem.head _
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 16 = 2 := by decide
  refine ⟨Step.siteLoadUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words 2) _ 16 0#5 4#64 B.H hbt hInv.rdd (fun h => absurd h (by decide))
    (by rw [db]; decide) (fun i hi => ?_) (fun i hi => ?_) ?_, ?_⟩
  · rw [ha, hr i (by rw [db] at hi; exact hi)]
    rfl
  · rw [ha]
    exact hInv.nl _ (List.mem_append_left _ hm) i (by rw [db] at hi; exact hi)
  · rw [ha, db]
    exact hl
  · unfold ldVal
    rw [ha, rdv_eq hr]
    have hval : IsaWitness.Forms.Impl.LdstKit.loadVal 16 32 false
        (Sail.BitVec.castWidth e.h) = e.h.setWidth 64 := by
      rw [KitLoad.castWidth_same]
      apply BitVec.eq_of_toNat_eq
      rw [KitLoad.loadVal_w_zx (by decide), BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    rw [← hval]
    exact LineCert.loadBindsB_of_view_n (inv := invF) hCL hS4 B.H hInv.rdd
      (words 2) _ 16 32 false 0#5 4#64 e.h hal (by rw [ha]; exact hr)

omit hP hClean hDraws in
theorem site_3 (e : Ent) (hok : e.Ok)
    (s0 s : State) (hInv : Inv e s0 3 s)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF s c acc (words 3) sF) (hbt : (seeReset s).regs.PSTATE.BTYPE = 0#2) :
    Site 3 (seeReset s) := by
  obtain ⟨ha, hr⟩ := loadFacts3 e hok s0 s hInv
  have hgot : e.gotA.toNat = e.b.toNat + 0x45ae90 :=
    KitPie.atB_toNat (a := 0x45ae90#64) hok.hl (by decide)
  have low := hok.hl
  unfold KitPie.LowImage hiGot at low
  have al := hok.hb
  unfold KitPie.Aligned at al
  have hal : IsaWitness.Std.Mem.Store.isAligned
      (KitLdpPost.baseVal 10#5 (seeReset s).regs + 3728#64) 8 = true := by
    rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    rw [hgot]; omega
  have hl : e.gotA.toNat + 8 ≤ 2 ^ 55 := by
    rw [hgot]; omega
  have hm : (e.gotA, 8) ∈ e.loads :=
    List.Mem.tail _ (List.Mem.head _)
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  refine ⟨Step.siteLoadUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words 3) _ 64 10#5 3728#64 B.H hbt hInv.rdd (fun h => absurd h (by decide))
    (by rw [db]; decide) (fun i hi => ?_) (fun i hi => ?_) ?_, ?_⟩
  · rw [ha, hr i (by rw [db] at hi; exact hi)]
    rfl
  · rw [ha]
    exact hInv.nl _ (List.mem_append_left _ hm) i (by rw [db] at hi; exact hi)
  · rw [ha, db]
    exact hl
  · unfold ldVal
    rw [ha, rdv_eq hr, BitVec.setWidth_eq]
    exact LineCert.loadBindsB_of_view (inv := invF) hCL hS4 B.H hInv.rdd
      (words 3) _ 10#5 3728#64 e.got hal (by rw [ha]; exact hr)

omit hP hClean hDraws in
theorem site_7 (e : Ent) (hok : e.Ok) (al : e.got.toNat % 8 = 0)
    (s0 s : State) (hInv : Inv e s0 7 s)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF s c acc (words 7) sF) (hbt : (seeReset s).regs.PSTATE.BTYPE = 0#2) :
    Site 7 (seeReset s) := by
  obtain ⟨ha, hr⟩ := loadFacts7 e hok s0 s hInv
  have hal : IsaWitness.Std.Mem.Store.isAligned
      (KitLdpPost.baseVal 10#5 (seeReset s).regs + 0#64) 8 = true := by
    rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    exact al
  have hl : e.got.toNat + 8 ≤ 2 ^ 55 := by
    exact hok.gLo
  have hm : (e.got, 8) ∈ e.loads :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  refine ⟨Step.siteLoadUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words 7) _ 64 10#5 0#64 B.H hbt hInv.rdd (fun h => absurd h (by decide))
    (by rw [db]; decide) (fun i hi => ?_) (fun i hi => ?_) ?_, ?_⟩
  · rw [ha, hr i (by rw [db] at hi; exact hi)]
    rfl
  · rw [ha]
    exact hInv.nl _ (List.mem_append_left _ hm) i (by rw [db] at hi; exact hi)
  · rw [ha, db]
    exact hl
  · unfold ldVal
    rw [ha, rdv_eq hr, BitVec.setWidth_eq]
    exact LineCert.loadBindsB_of_view (inv := invF) hCL hS4 B.H hInv.rdd
      (words 7) _ 10#5 0#64 e.nv hal (by rw [ha]; exact hr)


end HM

end IsaWitness.Release.Function.IsCanonical.SegB
