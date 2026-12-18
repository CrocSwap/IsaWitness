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
theorem site_13 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 13 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 13) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 13 (seeReset t) := by
  have al := hok.slotAl
  have low := hok.slotLo
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  have ha : KitLdpPost.baseVal 9#5 (seeReset t).regs + 280#64 = e.slot := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[9] + 280#64 = _
    rw [hI.gpr, e.g13_9]
  have hal : IsaWitness.Std.Mem.Store.isAligned
      (KitLdpPost.baseVal 9#5 (seeReset t).regs + 280#64) 8 = true := by
    rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    exact al
  have hl : (e.slot).toNat + 8 ≤ 2 ^ 55 := by exact low
  have hr : ∀ i < 8, el0ReadByte? (seeReset t) (e.slot + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.pg i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.page i hi
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  refine ⟨Step.siteLoadUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words 13) _ 64 9#5 280#64 B.H hbt hI.rdd (fun h => absurd h (by decide))
    (by rw [db]; decide) (fun i hi => ?_) (fun i hi => ?_) ?_, ?_⟩
  · rw [ha, hr i (by rw [db] at hi; exact hi)]
    rfl
  · rw [ha]
    exact hI.nl (e.slot, 8) (by simp [Ent.loads]) i (by rw [db] at hi; exact hi)
  · rw [ha, db]
    exact hl
  · have hv : ldVal 8 9#5 280#64 (seeReset t) = e.pg := by
      unfold ldVal
      rw [ha, BitVec.setWidth_eq]
      exact rdv_eq hr
    unfold ldVal at hv
    unfold ldVal
    rw [hv]
    exact LineCert.loadBindsB_of_view (inv := invF) hCL hS4 B.H hI.rdd
      (words 13) _ 9#5 280#64 e.pg hal (by rw [ha]; exact hr)

omit hP hClean hDraws in
theorem site_15 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 15 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 15) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 15 (seeReset t) := by
  have al := hok.pgAl
  have low := hok.pgLo
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  have ha : KitLdpPost.baseVal 9#5 (seeReset t).regs + 8#64 = e.pg + 8#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[9] + 8#64 = _
    rw [hI.gpr, e.g15_9]
  have hal : IsaWitness.Std.Mem.Store.isAligned
      (KitLdpPost.baseVal 9#5 (seeReset t).regs + 8#64) 8 = true := by
    rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    bv_omega
  have hl : (e.pg + 8#64).toNat + 8 ≤ 2 ^ 55 := by bv_omega
  have hr : ∀ i < 8, el0ReadByte? (seeReset t) (e.pg + 8#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.base i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.head i hi
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  refine ⟨Step.siteLoadUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words 15) _ 64 9#5 8#64 B.H hbt hI.rdd (fun h => absurd h (by decide))
    (by rw [db]; decide) (fun i hi => ?_) (fun i hi => ?_) ?_, ?_⟩
  · rw [ha, hr i (by rw [db] at hi; exact hi)]
    rfl
  · rw [ha]
    exact hI.nl (e.pg + 8#64, 8) (by simp [Ent.loads]) i (by rw [db] at hi; exact hi)
  · rw [ha, db]
    exact hl
  · have hv : ldVal 8 9#5 8#64 (seeReset t) = e.base := by
      unfold ldVal
      rw [ha, BitVec.setWidth_eq]
      exact rdv_eq hr
    unfold ldVal at hv
    unfold ldVal
    rw [hv]
    exact LineCert.loadBindsB_of_view (inv := invF) hCL hS4 B.H hI.rdd
      (words 15) _ 9#5 8#64 e.base hal (by rw [ha]; exact hr)

omit hP hClean hDraws in
theorem site_17 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 17 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 17) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 17 (seeReset t) := by
  have al := hok.baseAl
  have low := hok.baseLo
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs + 0#64 = e.base := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] + 0#64 = _
    rw [hI.gpr, e.g17_0, BitVec.add_zero]
  have hal : IsaWitness.Std.Mem.Store.isAligned
      (KitLdpPost.baseVal 0#5 (seeReset t).regs + 0#64) 8 = true := by
    rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    exact al
  have hl : (e.base).toNat + 8 ≤ 2 ^ 55 := by exact low
  have hr : ∀ i < 8, el0ReadByte? (seeReset t) (e.base + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.next i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.link i hi
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  refine ⟨Step.siteLoadUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words 17) _ 64 0#5 0#64 B.H hbt hI.rdd (fun h => absurd h (by decide))
    (by rw [db]; decide) (fun i hi => ?_) (fun i hi => ?_) ?_, ?_⟩
  · rw [ha, hr i (by rw [db] at hi; exact hi)]
    rfl
  · rw [ha]
    exact hI.nl (e.base, 8) (by simp [Ent.loads]) i (by rw [db] at hi; exact hi)
  · rw [ha, db]
    exact hl
  · have hv : ldVal 8 0#5 0#64 (seeReset t) = e.next := by
      unfold ldVal
      rw [ha, BitVec.setWidth_eq]
      exact rdv_eq hr
    unfold ldVal at hv
    unfold ldVal
    rw [hv]
    exact LineCert.loadBindsB_of_view (inv := invF) hCL hS4 B.H hI.rdd
      (words 17) _ 0#5 0#64 e.next hal (by rw [ha]; exact hr)

omit hP hClean hDraws in
theorem site_18 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 18 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 18) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 18 (seeReset t) := by
  have al := hok.pgAl
  have low := hok.pgLo
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 32 = 4 := by decide
  have ha : KitLdpPost.baseVal 9#5 (seeReset t).regs + 16#64 = e.pg + 16#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[9] + 16#64 = _
    rw [hI.gpr, e.g18_9]
  have hal : IsaWitness.Std.Mem.Store.isAligned
      (KitLdpPost.baseVal 9#5 (seeReset t).regs + 16#64) 4 = true := by
    rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    bv_omega
  have hl : (e.pg + 16#64).toNat + 4 ≤ 2 ^ 55 := by bv_omega
  have hr : ∀ i < 4, el0ReadByte? (seeReset t) (e.pg + 16#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.used i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.count i hi
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  refine ⟨Step.siteLoadUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words 18) _ 32 9#5 16#64 B.H hbt hI.rdd (fun h => absurd h (by decide))
    (by rw [db]; decide) (fun i hi => ?_) (fun i hi => ?_) ?_, ?_⟩
  · rw [ha, hr i (by rw [db] at hi; exact hi)]
    rfl
  · rw [ha]
    exact hI.nl (e.pg + 16#64, 4) (by simp [Ent.loads]) i (by rw [db] at hi; exact hi)
  · rw [ha, db]
    exact hl
  · have hv : ldVal 4 9#5 16#64 (seeReset t) = e.used.setWidth 64 := by
      unfold ldVal
      rw [ha]
      congr 1; exact rdv_eq hr
    unfold ldVal at hv
    unfold ldVal
    rw [hv]
    exact LineCert.loadBindsB_of_view_w (inv := invF) hCL hS4 B.H hI.rdd
      (words 18) _ 9#5 16#64 e.used hal (by rw [ha]; exact hr)

omit hP hClean hDraws in
theorem site_24 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 24 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 24) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 24 (seeReset t) := by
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
  have hr : ∀ i < 8, el0ReadByte? (seeReset t) (e.sp - 16#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.g0[19] i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.saved i hi
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  refine ⟨Step.siteLoadUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words 24) _ 64 31#5 16#64 B.H hbt hI.rdd (fun _ => hsp)
    (by rw [db]; decide) (fun i hi => ?_) (fun i hi => ?_) ?_, ?_⟩
  · rw [ha, hr i (by rw [db] at hi; exact hi)]
    rfl
  · rw [ha]
    exact hI.nl (e.sp - 16#64, 8) (by simp [Ent.loads]) i (by rw [db] at hi; exact hi)
  · rw [ha, db]
    exact hl
  · have hv : ldVal 8 31#5 16#64 (seeReset t) = e.g0[19] := by
      unfold ldVal
      rw [ha, BitVec.setWidth_eq]
      exact rdv_eq hr
    unfold ldVal at hv
    unfold ldVal
    rw [hv]
    exact LineCert.loadBindsB_of_view (inv := invF) hCL hS4 B.H hI.rdd
      (words 24) _ 31#5 16#64 e.g0[19] hal (by rw [ha]; exact hr)


end HM

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
