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

open IsaWitness.Std.Mem.Store IsaWitness.Release.Export.WriteReadyViewAF
variable {inv : InventoryWitnesses}
omit hP hClean hDraws in
/-- **An `STP` signed-offset site from its view facts**, any base. -/
theorem siteStpOffW_of_view {canon : InventoryWitnesses} {u : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (w : BitVec 32)
    (x : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.Fields)
    (H : S3HypFullG canon inv u c acc) (hbt : u.regs.PSTATE.BTYPE = 0#2)
    (sep : IsaWitness.Cycle.Proof.L6.L3A.ReadDescDisjoint u)
    (hspA : x.Rn.toNat = 31 →
      (u.regs.SP_EL0 != ArmFull.Functions.Align_bits u.regs.SP_EL0 16) = false)
    (hw : ∀ i < 8, (el0Write? u (KitLdpPost.baseVal x.Rn u.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x + BitVec.ofNat 64 i)).isSome)
    (hal : isAligned (KitLdpPost.baseVal x.Rn u.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x) 8 = true)
    (hlow : (KitLdpPost.baseVal x.Rn u.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x).toNat + 8 ≤ 2 ^ 55) :
    siteStpOffW w x u := by
  haveI : IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StorePair.Facts :=
    IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts
  rintro s0 ⟨sF, drawn, reach⟩
  have hsp : s0.regs.SP_EL0 = u.regs.SP_EL0 :=
    (IsaWitness.Std.SveV1.prefixView hS4 (reachFetchHyp H) reach).2.2.2.1
  obtain ⟨-, -, -, hbe, hlse⟩ :=
    site_mem IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.form.seeIndex H reach
  refine ⟨site_bti hS4 _ H reach hbt, fun h31 => ?_, hlse, hbe, fun st D hr hm => ?_⟩
  · unfold IsaWitness.Forms.Impl.LdstKit.spBad
    rw [show (Register.SEE.set IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.form.seeIndex
      s0.regs).SP_EL0 = s0.regs.SP_EL0 from rfl, hsp, hspA h31, Bool.and_false]
  · obtain ⟨-, -, hg⟩ := site_view hCL hS4 H reach sep hr hm
    have hspt : st.regs.SP_EL0 = u.regs.SP_EL0 := by rw [hr]; exact hsp
    have hbase : KitLdpPost.baseVal x.Rn st.regs = KitLdpPost.baseVal x.Rn u.regs :=
      KitLdpPost.baseVal_congr x.Rn hg hspt
    have h8 : IsaWitness.Forms.Impl.LdstKit.pbytes2 32 = 8 := by decide
    rw [hbase, h8]
    refine ⟨store_writeReady_af hCL hS4 H reach hr hm hw hal (by decide) (pair := true)
      (fun _ => Or.inl rfl) hlow _ D, ?_,
      IsaWitness.Std.Mem.Store.inQuantity16_of_aligned (by decide) hal⟩
    unfold isAligned at hal ⊢
    simp only [beq_iff_eq] at hal ⊢
    omega

omit hP hClean hDraws in
theorem site_0 (e : Ent) (hok : e.Ok) (hal : e.blk.toNat % 8 = 0)
    (s0 t : State) (hInv : Inv e s0 0 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 0) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 0 (seeReset t) := by
  have hva : KitLdpPost.baseVal x26.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x26 = e.blk + 8#64 := by
    have ho : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x26 = 8#64 := by
      decide +kernel
    rw [ho]
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] + 8#64 = _
    rw [hInv.gpr, e.g0_0]
  have hslot : (e.blk + 8#64, 16) ∈ e.stores :=
    List.Mem.head _
  refine Step.siteStpOffHalf_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words 0) x26 B.H hbt hInv.rdd (fun h => absurd h (by decide))
    (fun i hi => ?_) (fun i hi => ?_) ?_ ?_
  · rw [hva]
    exact hInv.wr _ hslot i hi
  · rw [hva]
    exact hInv.nl _ (List.mem_append_right _ hslot) i hi
  · rw [hva]
    unfold isAligned
    simp only [beq_iff_eq]
    have := hok.blkLo
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [hva]
    have := hok.blkLo
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

omit hP hClean hDraws in
theorem site_6 (e : Ent) (hok : e.Ok) (hal : e.blk.toNat % 8 = 0)
    (s0 t : State) (hInv : Inv e s0 6 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 6) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 6 (seeReset t) := by
  have hva : KitLdpPost.baseVal x32.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x32 = e.blk := by
    have ho : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x32 = 0#64 := by
      decide +kernel
    rw [ho]
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] + 0#64 = _
    rw [hInv.gpr, e.g6_0, BitVec.add_zero]
  have hslot : (e.blk, 8) ∈ e.stores :=
    List.Mem.tail _ (List.Mem.head _)
  refine siteStpOffW_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words 6) x32 B.H hbt hInv.rdd (fun h => absurd h (by decide))
    (fun i hi => ?_) ?_ ?_
  · rw [hva]
    exact hInv.wr _ hslot i hi
  · rw [hva]
    unfold isAligned
    simp only [beq_iff_eq]
    have := hok.blkLo
    exact hal
  · rw [hva]
    have := hok.blkLo
    omega

omit hP hClean hDraws in
theorem site_8 (e : Ent) (hok : e.Ok) (hal : e.blk.toNat % 8 = 0)
    (s0 t : State) (hInv : Inv e s0 8 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 8) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 8 (seeReset t) := by
  have hva : KitLdpPost.baseVal x34.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x34 = e.blk + 24#64 := by
    have ho : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x34 = 24#64 := by
      decide +kernel
    rw [ho]
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] + 24#64 = _
    rw [hInv.gpr, e.g8_0]
  have hslot : (e.blk + 24#64, 16) ∈ e.stores :=
    List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  refine Step.siteStpOffHalf_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words 8) x34 B.H hbt hInv.rdd (fun h => absurd h (by decide))
    (fun i hi => ?_) (fun i hi => ?_) ?_ ?_
  · rw [hva]
    exact hInv.wr _ hslot i hi
  · rw [hva]
    exact hInv.nl _ (List.mem_append_right _ hslot) i hi
  · rw [hva]
    unfold isAligned
    simp only [beq_iff_eq]
    have := hok.blkLo
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · rw [hva]
    have := hok.blkLo
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega


end HM

end IsaWitness.Release.Function.IsCanonical.SegB
