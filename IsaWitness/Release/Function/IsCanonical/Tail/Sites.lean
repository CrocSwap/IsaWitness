/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Tail.Next
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.HS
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
namespace IsaWitness.Release.Function.IsCanonical.Tail
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false


open Push (rdv ldVal rdv_eq)

open IsaWitness.Std.Translate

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
theorem Inv.pairView {e : Ent} {s0 t : State} {k : Nat} (hI : Inv e s0 k t)
    (hok : e.Ok) (off : Nat) (ho : off ≤ 48) (x y : BitVec 64)
    (rx : e.Reads (e.sp + BitVec.ofNat 64 off) x)
    (ry : e.Reads (e.sp + BitVec.ofNat 64 (off + 8)) y) :
    LdpView (e.sp + BitVec.ofNat 64 off) x y (seeReset t) ∧
    rdv 8 (seeReset t) (e.sp + BitVec.ofNat 64 off) = x ∧
    rdv 8 (seeReset t) (e.sp + BitVec.ofNat 64 off + 8#64) = y := by
  have lo := hok.spLo
  have l := hI.slot hok off (by omega) x rx
  have h := hI.slot hok (off + 8) (by omega) y ry
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
  refine ⟨⟨hI.rdd, fun i hi => ?_, fun i hi => ?_, ?_⟩, rdv_eq l, rdv_eq h⟩
  · rw [Push.pair16_le]
    rcases Nat.lt_or_ge i 8 with hi' | hi'
    · rw [l i hi', Push.le_app_lo _ _ i hi']
    · obtain ⟨j, rfl⟩ : ∃ j, i = 8 + j := ⟨i - 8, by omega⟩
      have eq : BitVec.ofNat 64 (8 + j) = 8#64 + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [eq, ← BitVec.add_assoc, h j (by omega), Push.le_app_hi _ _ j (by omega)]
  · exact hI.normal off i (by omega)
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

omit hP hClean hDraws in
theorem site_3 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 3 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 3) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 3 (seeReset t) := by
  have ha : KitLdpPost.baseVal 31#5 (seeReset t).regs = e.sp := hI.sp
  have p := hI.pairView hok 48 (by decide) e.saved[20] e.saved[19]
    hok.r20 hok.r19
  show siteLdpB (words 3) x48
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 48#64))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 48#64 + 8#64)) (seeReset t)
  rw [ha, p.2.1, p.2.2]
  refine LineCert.siteLdpB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    x48 e.saved[20] e.saved[19] (words 3) B.H hbt (fun _ => ?_) ?_
  · apply Push.spA_of
    show t.regs.SP_EL0.toNat % 16 = 0
    rw [hI.sp]
    exact hok.al
  · rw [show x48.Rn = 31#5 from rfl, ha,
      show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x48 = 48#64 by decide]
    exact p.1

omit hP hClean hDraws in
theorem site_5 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 5 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 5) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 5 (seeReset t) := by
  have ha : KitLdpPost.baseVal 31#5 (seeReset t).regs = e.sp := hI.sp
  have p := hI.pairView hok 32 (by decide) e.saved[22] e.saved[21]
    hok.r22 hok.r21
  show siteLdpB (words 5) x50
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 32#64))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 32#64 + 8#64)) (seeReset t)
  rw [ha, p.2.1, p.2.2]
  refine LineCert.siteLdpB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    x50 e.saved[22] e.saved[21] (words 5) B.H hbt (fun _ => ?_) ?_
  · apply Push.spA_of
    show t.regs.SP_EL0.toNat % 16 = 0
    rw [hI.sp]
    exact hok.al
  · rw [show x50.Rn = 31#5 from rfl, ha,
      show IsaWitness.Forms.Impl.Forms.LoadStore.LdpOffset.offset x50 = 32#64 by decide]
    exact p.1

omit hP hClean hDraws in
theorem site_6 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 6 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 6) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 6 (seeReset t) := by
  have ha : KitLdpPost.baseVal 31#5 (seeReset t).regs = e.sp := hI.sp
  have p := hI.pairView hok 0 (by decide) e.saved[29] e.saved[30]
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hok.r29) hok.r30
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at p
  show siteLdpPost (words 6) x51
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 8#64)) (seeReset t)
  rw [ha, p.2.1, p.2.2]
  refine LineCert.siteLdpPost_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    x51 e.saved[29] e.saved[30] (words 6) B.H hbt (fun _ => ?_) ?_
  · apply Push.spA_of
    show t.regs.SP_EL0.toNat % 16 = 0
    rw [hI.sp]
    exact hok.al
  · rw [show x51.Rn = 31#5 from rfl, ha]
    exact p.1

omit hP hClean hDraws in
theorem site_4 (e : Ent) (hok : e.Ok) (s0 s : State) (hInv : Inv e s0 4 s)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF s c acc (words 4) sF) (hbt : (seeReset s).regs.PSTATE.BTYPE = 0#2) :
    Site 4 (seeReset s) := by
  have ha : KitLdpPost.baseVal 31#5 (seeReset s).regs = e.sp := hInv.sp
  have hr := hInv.slot hok 16 (by decide) _ hok.r23
  have lo := hok.spLo
  have hal : IsaWitness.Std.Mem.Store.isAligned
      (KitLdpPost.baseVal 31#5 (seeReset s).regs + 16#64) 8 = true := by
    rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    have := hok.al
    simp only [beq_iff_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  refine ⟨Step.siteLoadUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words 4) _ 64 31#5 16#64 B.H hbt hInv.rdd (fun _ => ?_)
    (by rw [db]; decide) (fun i hi => ?_) (fun i hi => ?_) ?_, ?_⟩
  · apply Push.spA_of
    show s.regs.SP_EL0.toNat % 16 = 0
    rw [hInv.sp]
    exact hok.al
  · rw [ha, hr i (by rw [db] at hi; exact hi)]
    rfl
  · rw [ha]
    exact hInv.normal 16 i (by rw [db] at hi; omega)
  · rw [ha, db]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · unfold ldVal
    rw [ha, rdv_eq hr, BitVec.setWidth_eq]
    exact LineCert.loadBindsB_of_view (inv := invF) hCL hS4 B.H hInv.rdd
      (words 4) _ 31#5 16#64 e.saved[23] hal (by rw [ha]; exact hr)

end HM
end IsaWitness.Release.Function.IsCanonical.Tail
