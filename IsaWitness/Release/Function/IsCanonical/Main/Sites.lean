/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Main.Next
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.HS2
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.HM4
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Sites2
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.SitesC3
/-!
# `Release.Function.IsCanonical.Main.Sites`: segment A's next-step sites

`site_1`, `site_2`, `site_6` (the limb-pair loads), `site_13`-`site_16` (the frame's stores, from
the invariant's writability and the aligned low stack) and `hSall`: the site of step `k + 1` at
the end state of step `k` (`siteReg_of`, `siteBcond_of`, `siteBl_of` for the others).
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical.Main
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false


open Push (rdv rdv_eq spA_of)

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
/-- **The LDP site at step 1** (limb slots at `X0 + 24`). -/
theorem site_1 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 1 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 1) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 1 (seeReset t) := by
  have lo := hok.aLo
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs = e.a := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] = _
    rw [hI.gpr, e.g1_0]
  have l : ∀ i < 8, el0ReadByte? (seeReset t) (e.a + 24#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.l2 i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.r2 i hi
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  have h : ∀ i < 8, el0ReadByte? (seeReset t) (e.a + 24#64 + 8#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.l3 i) := by
    intro i hi
    rw [show e.a + 24#64 + 8#64 = e.a + 32#64 by rw [BitVec.add_assoc]; rfl,
      hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.r3 i hi
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  show siteLdpB (words 1) x1
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 0#5 (seeReset t).regs + 24#64))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 0#5 (seeReset t).regs + 24#64 + 8#64)) (seeReset t)
  rw [ha, rdv_eq l, rdv_eq h]
  have hb : KitLdpPost.baseVal x1.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x1 = e.a + 24#64 := by
    rw [show x1.Rn = 0#5 from rfl, ha,
      show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x1 = 24#64 by decide]
  refine LineCert.siteLdpB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    x1 e.l2 e.l3 (words 1) B.H hbt (fun h => absurd h (by decide))
    ⟨hI.rdd, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [hb, Push.pair16_le]
    rcases Nat.lt_or_ge i 8 with hi' | hi'
    · rw [l i hi', Push.le_app_lo _ _ i hi']
    · obtain ⟨j, rfl⟩ : ∃ j, i = 8 + j := ⟨i - 8, by omega⟩
      have eq : BitVec.ofNat 64 (8 + j) = 8#64 + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [eq, ← BitVec.add_assoc, h j (by omega), Push.le_app_hi _ _ j (by omega)]
  · rw [hb]
    exact hI.nl (e.a + 24#64, 16) (by simp [Ent.loads]) i hi
  · rw [hb]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

omit hP hClean hDraws in
/-- **The LDP site at step 2** (limb slots at `X0 + 40`). -/
theorem site_2 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 2 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 2) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 2 (seeReset t) := by
  have lo := hok.aLo
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs = e.a := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] = _
    rw [hI.gpr, e.g2_0]
  have l : ∀ i < 8, el0ReadByte? (seeReset t) (e.a + 40#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.l4 i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.r4 i hi
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  have h : ∀ i < 8, el0ReadByte? (seeReset t) (e.a + 40#64 + 8#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.l5 i) := by
    intro i hi
    rw [show e.a + 40#64 + 8#64 = e.a + 48#64 by rw [BitVec.add_assoc]; rfl,
      hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.r5 i hi
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  show siteLdpB (words 2) x2
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 0#5 (seeReset t).regs + 40#64))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 0#5 (seeReset t).regs + 40#64 + 8#64)) (seeReset t)
  rw [ha, rdv_eq l, rdv_eq h]
  have hb : KitLdpPost.baseVal x2.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x2 = e.a + 40#64 := by
    rw [show x2.Rn = 0#5 from rfl, ha,
      show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x2 = 40#64 by decide]
  refine LineCert.siteLdpB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    x2 e.l4 e.l5 (words 2) B.H hbt (fun h => absurd h (by decide))
    ⟨hI.rdd, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [hb, Push.pair16_le]
    rcases Nat.lt_or_ge i 8 with hi' | hi'
    · rw [l i hi', Push.le_app_lo _ _ i hi']
    · obtain ⟨j, rfl⟩ : ∃ j, i = 8 + j := ⟨i - 8, by omega⟩
      have eq : BitVec.ofNat 64 (8 + j) = 8#64 + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [eq, ← BitVec.add_assoc, h j (by omega), Push.le_app_hi _ _ j (by omega)]
  · rw [hb]
    exact hI.nl (e.a + 40#64, 16) (by simp [Ent.loads]) i hi
  · rw [hb]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

omit hP hClean hDraws in
/-- **The LDP site at step 6** (limb slots at `X0 + 56`). -/
theorem site_6 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 6 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 6) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 6 (seeReset t) := by
  have lo := hok.aLo
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs = e.a := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] = _
    rw [hI.gpr, e.g6_0]
  have l : ∀ i < 8, el0ReadByte? (seeReset t) (e.a + 56#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.l6 i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.r6 i hi
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  have h : ∀ i < 8, el0ReadByte? (seeReset t) (e.a + 56#64 + 8#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.l7 i) := by
    intro i hi
    rw [show e.a + 56#64 + 8#64 = e.a + 64#64 by rw [BitVec.add_assoc]; rfl,
      hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.r7 i hi
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  show siteLdpB (words 6) x6
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 0#5 (seeReset t).regs + 56#64))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 0#5 (seeReset t).regs + 56#64 + 8#64)) (seeReset t)
  rw [ha, rdv_eq l, rdv_eq h]
  have hb : KitLdpPost.baseVal x6.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x6 = e.a + 56#64 := by
    rw [show x6.Rn = 0#5 from rfl, ha,
      show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x6 = 56#64 by decide]
  refine LineCert.siteLdpB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    x6 e.l6 e.l7 (words 6) B.H hbt (fun h => absurd h (by decide))
    ⟨hI.rdd, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [hb, Push.pair16_le]
    rcases Nat.lt_or_ge i 8 with hi' | hi'
    · rw [l i hi', Push.le_app_lo _ _ i hi']
    · obtain ⟨j, rfl⟩ : ∃ j, i = 8 + j := ⟨i - 8, by omega⟩
      have eq : BitVec.ofNat 64 (8 + j) = 8#64 + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [eq, ← BitVec.add_assoc, h j (by omega), Push.le_app_hi _ _ j (by omega)]
  · rw [hb]
    exact hI.nl (e.a + 56#64, 16) (by simp [Ent.loads]) i hi
  · rw [hb]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega


omit hP hClean hDraws in
/-- **The frame's `stp` pre-index site** (step 13, `SP - 64`). -/
theorem site_13 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 13 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 13) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 13 (seeReset t) := by
  have al := hok.spAl
  have low := hok.spLo
  have ha : KitLdpPost.baseVal x15.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset x15 = e.sp - 64#64 := by
    have ho : IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset x15 =
        0xffffffffffffffc0#64 := by decide +kernel
    rw [ho]
    show t.regs.SP_EL0 + _ = _
    rw [hI.sp]
    show e.sp + _ = _
    bv_omega
  have hsp : ((seeReset t).regs.SP_EL0 !=
      ArmFull.Functions.Align_bits (seeReset t).regs.SP_EL0 16) = false := by
    apply spA_of
    show t.regs.SP_EL0.toNat % 16 = 0
    rw [hI.sp]
    exact al
  refine Step.siteStpPre_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words 13) x15 B.H hbt
    hI.rdd (fun _ => hsp) (fun i hi => ?_) ?_ ?_
  · rw [ha]
    exact hI.wr (e.sp - 64#64, 16) (by simp [Ent.stores]) i hi
  · rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    bv_omega
  · rw [ha]
    bv_omega

omit hP hClean hDraws in
/-- **The frame's `str` site** (step 14, `SP + 16 = e.sp - 48`). -/
theorem site_14 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 14 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 14) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 14 (seeReset t) := by
  have al := hok.spAl
  have low := hok.spLo
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  have ha : KitLdpPost.baseVal 31#5 (seeReset t).regs + 16#64 = e.sp - 48#64 := by
    show t.regs.SP_EL0 + 16#64 = _
    rw [hI.sp]
    show e.sp - 64#64 + 16#64 = _
    bv_omega
  have hsp : ((seeReset t).regs.SP_EL0 !=
      ArmFull.Functions.Align_bits (seeReset t).regs.SP_EL0 16) = false := by
    apply spA_of
    show t.regs.SP_EL0.toNat % 16 = 0
    rw [hI.sp]
    show (e.sp - 64#64).toNat % 16 = 0
    bv_omega
  have hal : IsaWitness.Std.Mem.Store.isAligned
      (KitLdpPost.baseVal 31#5 (seeReset t).regs + 16#64) 8 = true := by
    rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    bv_omega
  have hl : (e.sp - 48#64).toNat + 8 ≤ 2 ^ 55 := by bv_omega
  refine Step.siteStoreUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words 14) _ 64 31#5 16#64 B.H hbt hI.rdd (fun _ => hsp) (fun i hi => ?_)
    (by rw [db]; exact hal) (by rw [db]; decide) ?_
  · unfold KitStore.storeVAB
    rw [ha]
    exact hI.wr (e.sp - 48#64, 8) (by simp [Ent.stores]) i (by rw [db] at hi; exact hi)
  · unfold KitStore.storeVAB
    rw [ha, db]
    exact hl

omit hP hClean hDraws in
/-- **A frame `stp` site** (step 15, `SP + 32`). -/
theorem site_15 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 15 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 15) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 15 (seeReset t) := by
  have al := hok.spAl
  have low := hok.spLo
  have ha : KitLdpPost.baseVal x17.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x17 = e.sp - 32#64 := by
    have ho : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x17 = 32#64 := by
      decide +kernel
    rw [ho]
    show t.regs.SP_EL0 + _ = _
    rw [hI.sp]
    show e.sp - 64#64 + _ = _
    bv_omega
  have hsp : ((seeReset t).regs.SP_EL0 !=
      ArmFull.Functions.Align_bits (seeReset t).regs.SP_EL0 16) = false := by
    apply spA_of
    show t.regs.SP_EL0.toNat % 16 = 0
    rw [hI.sp]
    show (e.sp - 64#64).toNat % 16 = 0
    bv_omega
  refine Step.siteStpOff_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words 15) x17 B.H hbt
    hI.rdd (fun _ => hsp) (fun i hi => ?_) ?_ ?_
  · rw [ha]
    exact hI.wr (e.sp - 32#64, 16) (by simp [Ent.stores]) i hi
  · rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    bv_omega
  · rw [ha]
    bv_omega

omit hP hClean hDraws in
/-- **A frame `stp` site** (step 16, `SP + 48`). -/
theorem site_16 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 16 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 16) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 16 (seeReset t) := by
  have al := hok.spAl
  have low := hok.spLo
  have ha : KitLdpPost.baseVal x18.Rn (seeReset t).regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x18 = e.sp - 16#64 := by
    have ho : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x18 = 48#64 := by
      decide +kernel
    rw [ho]
    show t.regs.SP_EL0 + _ = _
    rw [hI.sp]
    show e.sp - 64#64 + _ = _
    bv_omega
  have hsp : ((seeReset t).regs.SP_EL0 !=
      ArmFull.Functions.Align_bits (seeReset t).regs.SP_EL0 16) = false := by
    apply spA_of
    show t.regs.SP_EL0.toNat % 16 = 0
    rw [hI.sp]
    show (e.sp - 64#64).toNat % 16 = 0
    bv_omega
  refine Step.siteStpOff_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words 16) x18 B.H hbt
    hI.rdd (fun _ => hsp) (fun i hi => ?_) ?_ ?_
  · rw [ha]
    exact hI.wr (e.sp - 16#64, 16) (by simp [Ent.stores]) i hi
  · rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    bv_omega
  · rw [ha]
    bv_omega

omit hCL hS4 hP hClean hDraws in
theorem tinv_mp {e : Ent} {s0 : State} {k : Nat} {s : State}
    (h : TInv I hI (real := real) invF words Site (MP e s0) k s) :
    s.regs._PC = e.pcAt k ∧ TInv I hI (real := real) invF words Site (Inv e s0) k s :=
  ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩


/-- **The next step's site** at the cycle's end state. -/
theorem hSall (e : Ent) (hok : e.Ok) (s0 : State) (k : Nat)
    (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor) (sF : State)
    (hk : k + 1 < lenA) (hT : TInv I hI (real := real) invF words Site (MP e s0) k s)
    (hc : UserCycle real invF s t) (B : Start real invF t c acc (words (k + 1)) sF)
    (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) : Site (k + 1) (seeReset t) := by
  obtain ⟨hpc, hT'⟩ := tinv_mp I hI hT
  have hI1 := (hMall I hI hCL hS4 hP hClean hDraws e hok s0 k s t hk hpc hT' hc).2
  match k, hk with
  | 0, _ => exact site_1 hCL hS4 e hok s0 t hI1 B hbt
  | 1, _ => exact site_2 hCL hS4 e hok s0 t hI1 B hbt
  | 2, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 3) B.H hbt
  | 3, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 4) B.H hbt
  | 4, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 5) B.H hbt
  | 5, _ => exact site_6 hCL hS4 e hok s0 t hI1 B hbt
  | 6, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 7) B.H hbt
  | 7, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 8) B.H hbt
  | 8, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 9) B.H hbt
  | 9, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 10) B.H hbt
  | 10, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 11) B.H hbt
  | 11, _ => exact Step.siteBcond_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 12) B.H hbt
  | 12, _ => exact site_13 hCL hS4 e hok s0 t hI1 B hbt
  | 13, _ => exact site_14 hCL hS4 e hok s0 t hI1 B hbt
  | 14, _ => exact site_15 hCL hS4 e hok s0 t hI1 B hbt
  | 15, _ => exact site_16 hCL hS4 e hok s0 t hI1 B hbt
  | 16, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 17) B.H hbt
  | 17, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 18) B.H hbt
  | 18, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 19) B.H hbt
  | 19, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 20) B.H hbt
  | 20, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 21) B.H hbt
  | 21, _ => exact LineCert.siteReg_of (inv := invF) hS4 (words 22) B.H hbt
  | 22, _ => exact Step.siteBl_of (inv := invF) (hCL := hCL) (hS4 := hS4) (words 23) B.H hbt
  | k + 23, hk => simp only [lenA] at hk; omega

end HM

end IsaWitness.Release.Function.IsCanonical.Main
