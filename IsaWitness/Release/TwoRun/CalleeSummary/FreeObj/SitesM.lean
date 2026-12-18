/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Loads
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.LoadsR
public import IsaWitness.Release.TwoRun.CalleeSummary.FreeObj.Stores
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.SitesC3
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.LdrRegView
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.HS
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.HS2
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



open Push (rdv rdv_eq ldVal bit55_of_lt spA_of)
open IsaWitness.Std.Translate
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
omit hP hClean hDraws in
theorem site_ld64 {e : Ent} {s0 t : State} {k : Nat} (hI : Inv e s0 k t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words k) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2)
    (Rn : BitVec 5) (hRn : Rn.toNat ≠ 31) (off addr v : BitVec 64)
    (ha : KitLdpPost.baseVal Rn (seeReset t).regs + off = addr) (hr : e.Reads k addr v)
    (hal : addr.toNat % 8 = 0) (hlo : addr.toNat + 8 ≤ 2 ^ 55) (hm : (addr, 8) ∈ e.loads) :
    siteLd k Forms.LoadStore.LdrImmU.form.seeIndex 64 Rn off (seeReset t) := by
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  have hv : ∀ i < 8, el0ReadByte? (seeReset t) (addr + BitVec.ofNat 64 i) =
      some (Push.Ent.le v i) := fun i hi => by
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hr i (by omega)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  have hal' : IsaWitness.Std.Mem.Store.isAligned
      (KitLdpPost.baseVal Rn (seeReset t).regs + off) 8 = true := by
    rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    exact hal
  refine ⟨Step.siteLoadUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words k) _ 64 Rn off B.H hbt hI.rdd (fun h => absurd h hRn)
    (by rw [db]; decide) (fun i hi => ?_) (fun i hi => ?_) ?_, ?_⟩
  · rw [ha, hv i (by rw [db] at hi; exact hi)]
    rfl
  · rw [ha]
    exact hI.nl (addr, 8) hm i (by rw [db] at hi; exact hi)
  · rw [ha, db]
    exact hlo
  · have hval := ldVal_of_reads hI (n := 8) (by decide) Rn off addr v ha hr hlo
    show loadBindsB (words k) _ 64 64 false Rn off (ldVal 8 Rn off (seeReset t)) _
    rw [hval, BitVec.setWidth_eq]
    exact LineCert.loadBindsB_of_view (inv := invF) hCL hS4 B.H hI.rdd (words k) _ Rn off v
      hal' (by rw [ha]; exact hv)

omit hP hClean hDraws in
theorem site_ld32 {e : Ent} {s0 t : State} {k : Nat} (hI : Inv e s0 k t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words k) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2)
    (Rn : BitVec 5) (hRn : Rn.toNat ≠ 31) (off addr : BitVec 64) (v : BitVec 32)
    (ha : KitLdpPost.baseVal Rn (seeReset t).regs + off = addr) (hr : e.Reads k addr v)
    (hal : addr.toNat % 4 = 0) (hlo : addr.toNat + 4 ≤ 2 ^ 55) (hm : (addr, 4) ∈ e.loads) :
    siteLd k Forms.LoadStore.LdrImmU.form.seeIndex 32 Rn off (seeReset t) := by
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 32 = 4 := by decide
  have hv : ∀ i < 4, el0ReadByte? (seeReset t) (addr + BitVec.ofNat 64 i) =
      some (Push.Ent.le v i) := fun i hi => by
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hr i (by omega)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  have hal' : IsaWitness.Std.Mem.Store.isAligned
      (KitLdpPost.baseVal Rn (seeReset t).regs + off) 4 = true := by
    rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    exact hal
  refine ⟨Step.siteLoadUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words k) _ 32 Rn off B.H hbt hI.rdd (fun h => absurd h hRn)
    (by rw [db]; decide) (fun i hi => ?_) (fun i hi => ?_) ?_, ?_⟩
  · rw [ha, hv i (by rw [db] at hi; exact hi)]
    rfl
  · rw [ha]
    exact hI.nl (addr, 4) hm i (by rw [db] at hi; exact hi)
  · rw [ha, db]
    exact hlo
  · have hval := ldVal_of_reads hI (n := 4) (by decide) Rn off addr v ha hr hlo
    show loadBindsB (words k) _ 32 32 false Rn off (ldVal 4 Rn off (seeReset t)) _
    rw [hval]
    exact LineCert.loadBindsB_of_view_w (inv := invF) hCL hS4 B.H hI.rdd (words k) _ Rn off v
      hal' (by rw [ha]; exact hv)

omit hP hClean hDraws in
theorem site_st {e : Ent} {s0 t : State} {k : Nat} (hI : Inv e s0 k t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words k) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2)
    (dsz n : Nat) (hdb : IsaWitness.Forms.Impl.LdstKit.dbytes dsz = n) (hsz : n = 4 ∨ n = 8)
    (Rn : BitVec 5) (hRn : Rn.toNat ≠ 31) (off addr : BitVec 64)
    (ha : KitLdpPost.baseVal Rn (seeReset t).regs + off = addr)
    (hal : addr.toNat % n = 0) (hlo : addr.toNat + n ≤ 2 ^ 55) (hm : (addr, n) ∈ e.stores) :
    siteStoreUB (words k) Forms.LoadStore.StrImmU.form.seeIndex dsz Rn off (seeReset t) := by
  have hal' : IsaWitness.Std.Mem.Store.isAligned
      (KitLdpPost.baseVal Rn (seeReset t).regs + off) n = true := by
    rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    exact hal
  refine Step.siteStoreUB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words k) _ dsz Rn off B.H hbt hI.rdd (fun h => absurd h hRn) (fun i hi => ?_)
    (by rw [hdb]; exact hal') (by rcases hsz with h | h <;> rw [hdb, h] <;> decide) ?_
  · unfold KitStore.storeVAB
    rw [ha]
    exact hI.wr (addr, n) hm i (by rw [hdb] at hi; exact hi)
  · unfold KitStore.storeVAB
    rw [ha, hdb]
    exact hlo

omit hP hClean hDraws in
theorem site_0 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 0 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 0) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 0 (seeReset t) := by
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs + 4#64 = e.a + 4#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] + 4#64 = _
    rw [hI.gpr, e.g0_0]
  exact site_ld32 hCL hS4 hI B hbt 0#5 (by decide) 4#64 (e.a + 4#64) e.hi ha hok.hiR
    (by have := hok.aAl; have := hok.aLo; bv_omega)
    (by have := hok.aAl; have := hok.aLo; bv_omega)
    (by simp [Ent.loads])

omit hP hClean hDraws in
theorem site_12 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 12 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 12) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 12 (seeReset t) := by
  have ha : KitLdpPost.baseVal 8#5 (seeReset t).regs + 3520#64 = e.b + mapSlot := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[8] + 3520#64 = _
    rw [hI.gpr, e.g12_8, BitVec.add_assoc]
    rfl
  exact site_ld64 hCL hS4 hI B hbt 8#5 (by decide) 3520#64 (e.b + mapSlot) e.l1 ha hok.mapR
    (by have := hok.bAl; have := hok.bLo; show (e.b + 0x473dc0#64).toNat % 8 = 0; bv_omega)
    (by have := hok.bAl; have := hok.bLo; show (e.b + 0x473dc0#64).toNat + 8 ≤ 2 ^ 55; bv_omega)
    (by simp [Ent.loads])

omit hP hClean hDraws in
theorem site_18 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 18 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 18) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 18 (seeReset t) := by
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs + 0#64 = e.pg := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] + 0#64 = _
    rw [hI.gpr, e.g18_0, BitVec.add_zero]
  exact site_ld64 hCL hS4 hI B hbt 0#5 (by decide) 0#64 (e.pg) e.own ha hok.ownR
    (by have := hok.pgAl; have := hok.pgLo; bv_omega)
    (by have := hok.pgAl; have := hok.pgLo; bv_omega)
    (by simp [Ent.loads])

omit hP hClean hDraws in
theorem site_22 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 22 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 22) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 22 (seeReset t) := by
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs + 24#64 = e.pg + 24#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] + 24#64 = _
    rw [hI.gpr, e.g22_0]
  exact site_ld64 hCL hS4 hI B hbt 0#5 (by decide) 24#64 (e.pg + 24#64) e.head ha hok.headR
    (by have := hok.pgAl; have := hok.pgLo; bv_omega)
    (by have := hok.pgAl; have := hok.pgLo; bv_omega)
    (by simp [Ent.loads])

omit hP hClean hDraws in
theorem site_23 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 23 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 23) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 23 (seeReset t) := by
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs + 16#64 = e.pg + 16#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] + 16#64 = _
    rw [hI.gpr, e.g23_0]
  exact site_ld32 hCL hS4 hI B hbt 0#5 (by decide) 16#64 (e.pg + 16#64) e.used ha hok.usedR
    (by have := hok.pgAl; have := hok.pgLo; bv_omega)
    (by have := hok.pgAl; have := hok.pgLo; bv_omega)
    (by simp [Ent.loads])

omit hP hClean hDraws in
theorem site_24 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 24 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 24) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 24 (seeReset t) := by
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs + 24#64 = e.pg + 24#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] + 24#64 = _
    rw [hI.gpr, e.g24_0]
  exact site_st hCL hS4 hI B hbt 64 8 (by decide) (by decide) 0#5 (by decide) 24#64
    (e.pg + 24#64) ha (by have := hok.pgAl; have := hok.pgLo; bv_omega)
    (by have := hok.pgAl; have := hok.pgLo; bv_omega) (by simp [Ent.stores])

omit hP hClean hDraws in
theorem site_25 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 25 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 25) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 25 (seeReset t) := by
  have ha : KitLdpPost.baseVal 1#5 (seeReset t).regs + 0#64 = e.a := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[1] + 0#64 = _
    rw [hI.gpr, e.g25_1, BitVec.add_zero]
  exact site_st hCL hS4 hI B hbt 64 8 (by decide) (by decide) 1#5 (by decide) 0#64
    (e.a) ha (by have := hok.aAl; have := hok.aLo; bv_omega)
    (by have := hok.aAl; have := hok.aLo; bv_omega) (by simp [Ent.stores])

omit hP hClean hDraws in
theorem site_27 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 27 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 27) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 27 (seeReset t) := by
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs + 16#64 = e.pg + 16#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] + 16#64 = _
    rw [hI.gpr, e.g27_0]
  exact site_st hCL hS4 hI B hbt 32 4 (by decide) (by decide) 0#5 (by decide) 16#64
    (e.pg + 16#64) ha (by have := hok.pgAl; have := hok.pgLo; bv_omega)
    (by have := hok.pgAl; have := hok.pgLo; bv_omega) (by simp [Ent.stores])

omit hP hClean hDraws in
theorem site_15 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 15 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 15) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 15 (seeReset t) := by
  have ha : (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 8#5 (seeReset t).regs +
      Step.KitLoadReg.regOff 9#5 (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) 0
        (seeReset t).regs) = e.l1Slot := by
    rw [Step.KitLoadReg.regOff_lsl0]
    show t.regs.gpr[8] + t.regs.gpr[9] = _
    rw [hI.gpr, e.g15_8, e.g15_9]
  have al := hok.l1Al
  have low := hok.l1Lo
  have hv : ∀ i < 8, el0ReadByte? (seeReset t) (e.l1Slot + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.l2 i) := fun i hi => by
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.l1R i (by omega)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  have hval : ldValR 8#5 9#5 0 (seeReset t) = e.l2 := by
    unfold ldValR
    rw [ha, rdv_eq hv, BitVec.setWidth_eq]
  refine ⟨Step.siteLoadR_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words 15) _ 64 8#5
    9#5 _ 0 (by decide) (by decide) B.H hbt hI.rdd (by decide) (fun i hi => ?_)
    (fun i hi => ?_) ?_, ?_⟩
  · rw [ha, hv i (by have : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
                     omega)]
    rfl
  · rw [ha]
    exact hI.nl (e.l1Slot, 8) (by simp [Ent.loads]) i
      (by have : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
          omega)
  · rw [ha]
    exact low
  · show Step.loadBindsR (words 15) _ 64 64 false 8#5 9#5 _ 0 (ldValR 8#5 9#5 0 (seeReset t)) _
    rw [hval]
    exact Step.loadBindsR_of_view (inv := invF) hCL hS4 B.H hI.rdd (words 15) _ 8#5 9#5 _ 0
      e.l2 (by rw [ha]; unfold IsaWitness.Std.Mem.Store.isAligned; simp only [beq_iff_eq]; exact al)
      (by rw [ha]; exact hv)

omit hP hClean hDraws in
theorem site_16 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 16 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 16) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 16 (seeReset t) := by
  have ha : (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 8#5 (seeReset t).regs +
      Step.KitLoadReg.regOff 10#5 (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) 3
        (seeReset t).regs) = e.l2Slot := by
    rw [Step.KitLoadReg.regOff_lsl3]
    show t.regs.gpr[8] + t.regs.gpr[10] <<< 3 = _
    rw [hI.gpr, e.g16_8, e.g16_10]
  have al := hok.l2Al
  have low := hok.l2Lo
  have hv : ∀ i < 8, el0ReadByte? (seeReset t) (e.l2Slot + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.pg i) := fun i hi => by
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.l2R i (by omega)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  have hval : ldValR 8#5 10#5 3 (seeReset t) = e.pg := by
    unfold ldValR
    rw [ha, rdv_eq hv, BitVec.setWidth_eq]
  refine ⟨Step.siteLoadR_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words 16) _ 64 8#5
    10#5 _ 3 (by decide) (by decide) B.H hbt hI.rdd (by decide) (fun i hi => ?_)
    (fun i hi => ?_) ?_, ?_⟩
  · rw [ha, hv i (by have : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
                     omega)]
    rfl
  · rw [ha]
    exact hI.nl (e.l2Slot, 8) (by simp [Ent.loads]) i
      (by have : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
          omega)
  · rw [ha]
    exact low
  · show Step.loadBindsR (words 16) _ 64 64 false 8#5 10#5 _ 3 (ldValR 8#5 10#5 3 (seeReset t)) _
    rw [hval]
    exact Step.loadBindsR_of_view (inv := invF) hCL hS4 B.H hI.rdd (words 16) _ 8#5 10#5 _ 3
      e.pg (by rw [ha]; unfold IsaWitness.Std.Mem.Store.isAligned; simp only [beq_iff_eq]; exact al)
      (by rw [ha]; exact hv)


end HM

end IsaWitness.Release.TwoRun.CalleeSummary.FreeObj
