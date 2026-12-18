/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Loads
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.LoadsR
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Stores
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.PairsL
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.SitesC3
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.LdrRegView
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.HS
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.HS2
/-!
# `Release.TwoRun.CalleeSummary.DecRef.SitesM`: the trace's memory sites (D2309 C3)

Each memory word's site at the state reaching it, from the trace invariant's view, write and
normal-leaf facts (as `Alloc.LoadSites`/`StoreSites`/`PairSites`): `site_ld64`, `site_ld32`,
`site_st`, `site_stpOff` and the `ldp` / register-offset sites.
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
theorem site_stpOff {e : Ent} {s0 t : State} {k : Nat} (hI : Inv e s0 k t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words k) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2)
    (x : Forms.LoadStore.StpOffset.Fields) (addr : BitVec 64)
    (ha : KitLdpPost.baseVal x.Rn (seeReset t).regs + Forms.LoadStore.StpOffset.offset x = addr)
    (hsp : (seeReset t).regs.SP_EL0.toNat % 16 = 0)
    (hal : addr.toNat % 16 = 0) (hlo : addr.toNat + 16 ≤ 2 ^ 55) (hm : (addr, 16) ∈ e.stores) :
    siteStpOff (words k) x (seeReset t) := by
  refine Step.siteStpOff_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    (words k) x B.H hbt hI.rdd (fun _ => spA_of _ hsp) (fun i hi => ?_) ?_ ?_
  · rw [ha]
    exact hI.wr (addr, 16) hm i hi
  · rw [ha]
    unfold IsaWitness.Std.Mem.Store.isAligned
    simp only [beq_iff_eq]
    exact hal
  · rw [ha]
    exact hlo

omit hP hClean hDraws in
theorem site_1 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 1 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 1) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 1 (seeReset t) := by
  have hsp : (seeReset t).regs.SP_EL0 = e.sp - 64#64 := hI.sp
  refine site_stpOff hCL hS4 hI B hbt x1 (e.sp - 48#64) ?_ ?_ ?_ ?_ (by simp [Ent.stores])
  · have ho : Forms.LoadStore.StpOffset.offset x1 = 16#64 := by decide +kernel
    rw [ho]
    show (seeReset t).regs.SP_EL0 + 16#64 = _
    rw [hsp]
    bv_omega
  · rw [hsp]
    have := hok.spAl
    have := hok.spLo
    bv_omega
  · have := hok.spAl
    have := hok.spLo
    bv_omega
  · have := hok.spAl
    have := hok.spLo
    bv_omega

omit hP hClean hDraws in
theorem site_2 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 2 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 2) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 2 (seeReset t) := by
  have hsp : (seeReset t).regs.SP_EL0 = e.sp - 64#64 := hI.sp
  refine site_stpOff hCL hS4 hI B hbt x2 (e.sp - 32#64) ?_ ?_ ?_ ?_ (by simp [Ent.stores])
  · have ho : Forms.LoadStore.StpOffset.offset x2 = 32#64 := by decide +kernel
    rw [ho]
    show (seeReset t).regs.SP_EL0 + 32#64 = _
    rw [hsp]
    bv_omega
  · rw [hsp]
    have := hok.spAl
    have := hok.spLo
    bv_omega
  · have := hok.spAl
    have := hok.spLo
    bv_omega
  · have := hok.spAl
    have := hok.spLo
    bv_omega

omit hP hClean hDraws in
theorem site_3 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 3 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 3) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 3 (seeReset t) := by
  have hsp : (seeReset t).regs.SP_EL0 = e.sp - 64#64 := hI.sp
  refine site_stpOff hCL hS4 hI B hbt x3 (e.sp - 16#64) ?_ ?_ ?_ ?_ (by simp [Ent.stores])
  · have ho : Forms.LoadStore.StpOffset.offset x3 = 48#64 := by decide +kernel
    rw [ho]
    show (seeReset t).regs.SP_EL0 + 48#64 = _
    rw [hsp]
    bv_omega
  · rw [hsp]
    have := hok.spAl
    have := hok.spLo
    bv_omega
  · have := hok.spAl
    have := hok.spLo
    bv_omega
  · have := hok.spAl
    have := hok.spLo
    bv_omega

omit hP hClean hDraws in
theorem site_5 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 5 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 5) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 5 (seeReset t) := by
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs + 0#64 = e.a := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] + 0#64 = _
    rw [hI.gpr, e.g5_0, BitVec.add_zero]
  exact site_ld32 hCL hS4 hI B hbt 0#5 (by decide) 0#64 (e.a) e.rc ha hok.rcR
    (by have := hok.aAl; have := hok.aLo; bv_omega)
    (by have := hok.aAl; have := hok.aLo; bv_omega)
    (by simp [Ent.loads])

omit hP hClean hDraws in
theorem site_10 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 10 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 10) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 10 (seeReset t) := by
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs + 4#64 = e.a + 4#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] + 4#64 = _
    rw [hI.gpr, e.g10_0]
  exact site_ld32 hCL hS4 hI B hbt 0#5 (by decide) 4#64 (e.a + 4#64) e.hi ha hok.hiR
    (by have := hok.aAl; have := hok.aLo; bv_omega)
    (by have := hok.aAl; have := hok.aLo; bv_omega)
    (by simp [Ent.loads])

omit hP hClean hDraws in
theorem site_21 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 21 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 21) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 21 (seeReset t) := by
  have ha : KitLdpPost.baseVal 8#5 (seeReset t).regs + 3584#64 = e.b + mapSlot := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[8] + 3584#64 = _
    rw [hI.gpr, e.g21_8, BitVec.add_assoc]
    rfl
  exact site_ld64 hCL hS4 hI B hbt 8#5 (by decide) 3584#64 (e.b + mapSlot) e.l1 ha hok.mapR
    (by have := hok.bAl; have := hok.bLo; show (e.b + 0x473e00#64).toNat % 8 = 0; bv_omega)
    (by have := hok.bAl; have := hok.bLo; show (e.b + 0x473e00#64).toNat + 8 ≤ 2 ^ 55; bv_omega)
    (by simp [Ent.loads])

omit hP hClean hDraws in
theorem site_27 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 27 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 27) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 27 (seeReset t) := by
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs + 0#64 = e.pg := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] + 0#64 = _
    rw [hI.gpr, e.g27_0, BitVec.add_zero]
  exact site_ld64 hCL hS4 hI B hbt 0#5 (by decide) 0#64 (e.pg) e.own ha hok.ownR
    (by have := hok.pgAl; have := hok.pgLo; bv_omega)
    (by have := hok.pgAl; have := hok.pgLo; bv_omega)
    (by simp [Ent.loads])

omit hP hClean hDraws in
theorem site_31 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 31 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 31) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 31 (seeReset t) := by
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs + 24#64 = e.pg + 24#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] + 24#64 = _
    rw [hI.gpr, e.g31_0]
  exact site_ld64 hCL hS4 hI B hbt 0#5 (by decide) 24#64 (e.pg + 24#64) e.head ha hok.headR
    (by have := hok.pgAl; have := hok.pgLo; bv_omega)
    (by have := hok.pgAl; have := hok.pgLo; bv_omega)
    (by simp [Ent.loads])

omit hP hClean hDraws in
theorem site_32 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 32 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 32) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 32 (seeReset t) := by
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs + 16#64 = e.pg + 16#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] + 16#64 = _
    rw [hI.gpr, e.g32_0]
  exact site_ld32 hCL hS4 hI B hbt 0#5 (by decide) 16#64 (e.pg + 16#64) e.used ha hok.usedR
    (by have := hok.pgAl; have := hok.pgLo; bv_omega)
    (by have := hok.pgAl; have := hok.pgLo; bv_omega)
    (by simp [Ent.loads])

omit hP hClean hDraws in
theorem site_33 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 33 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 33) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 33 (seeReset t) := by
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs + 24#64 = e.pg + 24#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] + 24#64 = _
    rw [hI.gpr, e.g33_0]
  exact site_st hCL hS4 hI B hbt 64 8 (by decide) (by decide) 0#5 (by decide) 24#64
    (e.pg + 24#64) ha (by have := hok.pgAl; have := hok.pgLo; bv_omega)
    (by have := hok.pgAl; have := hok.pgLo; bv_omega) (by simp [Ent.stores])

omit hP hClean hDraws in
theorem site_34 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 34 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 34) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 34 (seeReset t) := by
  have ha : KitLdpPost.baseVal 1#5 (seeReset t).regs + 0#64 = e.a := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[1] + 0#64 = _
    rw [hI.gpr, e.g34_1, BitVec.add_zero]
  exact site_st hCL hS4 hI B hbt 64 8 (by decide) (by decide) 1#5 (by decide) 0#64
    (e.a) ha (by have := hok.aAl; have := hok.aLo; bv_omega)
    (by have := hok.aAl; have := hok.aLo; bv_omega) (by simp [Ent.stores])

omit hP hClean hDraws in
theorem site_36 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 36 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 36) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 36 (seeReset t) := by
  have ha : KitLdpPost.baseVal 0#5 (seeReset t).regs + 16#64 = e.pg + 16#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show t.regs.gpr[0] + 16#64 = _
    rw [hI.gpr, e.g36_0]
  exact site_st hCL hS4 hI B hbt 32 4 (by decide) (by decide) 0#5 (by decide) 16#64
    (e.pg + 16#64) ha (by have := hok.pgAl; have := hok.pgLo; bv_omega)
    (by have := hok.pgAl; have := hok.pgLo; bv_omega) (by simp [Ent.stores])

omit hP hClean hDraws in
theorem site_24 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 24 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 24) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 24 (seeReset t) := by
  have ha : (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 8#5 (seeReset t).regs +
      Step.KitLoadReg.regOff 9#5 (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) 0
        (seeReset t).regs) = e.l1Slot := by
    rw [Step.KitLoadReg.regOff_lsl0]
    show t.regs.gpr[8] + t.regs.gpr[9] = _
    rw [hI.gpr, e.g24_8, e.g24_9]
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
  refine ⟨Step.siteLoadR_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words 24) _ 64 8#5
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
  · show Step.loadBindsR (words 24) _ 64 64 false 8#5 9#5 _ 0 (ldValR 8#5 9#5 0 (seeReset t)) _
    rw [hval]
    exact Step.loadBindsR_of_view (inv := invF) hCL hS4 B.H hI.rdd (words 24) _ 8#5 9#5 _ 0
      e.l2 (by rw [ha]; unfold IsaWitness.Std.Mem.Store.isAligned; simp only [beq_iff_eq]; exact al)
      (by rw [ha]; exact hv)

omit hP hClean hDraws in
theorem site_25 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 25 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 25) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 25 (seeReset t) := by
  have ha : (IsaWitness.Forms.Impl.Forms.AddSubShift.rd64 8#5 (seeReset t).regs +
      Step.KitLoadReg.regOff 10#5 (IsaWitness.Forms.Impl.Forms.AddSubExtend.kind 3#3) 3
        (seeReset t).regs) = e.l2Slot := by
    rw [Step.KitLoadReg.regOff_lsl3]
    show t.regs.gpr[8] + t.regs.gpr[10] <<< 3 = _
    rw [hI.gpr, e.g25_8, e.g25_10]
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
  refine ⟨Step.siteLoadR_of_view (inv := invF) (hCL := hCL) (hS4 := hS4) (words 25) _ 64 8#5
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
  · show Step.loadBindsR (words 25) _ 64 64 false 8#5 10#5 _ 3 (ldValR 8#5 10#5 3 (seeReset t)) _
    rw [hval]
    exact Step.loadBindsR_of_view (inv := invF) hCL hS4 B.H hI.rdd (words 25) _ 8#5 10#5 _ 3
      e.pg (by rw [ha]; unfold IsaWitness.Std.Mem.Store.isAligned; simp only [beq_iff_eq]; exact al)
      (by rw [ha]; exact hv)

omit hP hClean hDraws in
theorem site_41 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 41 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 41) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 41 (seeReset t) := by
  have sp := hok.spLo
  have al := hok.spAl
  have ha : KitLdpPost.baseVal 31#5 (seeReset t).regs = e.sp - 64#64 := hI.sp
  have l : ∀ i < 8, el0ReadByte? (seeReset t) (e.sp - 16#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.g0[20] i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.r20 i (by omega)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      bv_omega
  have h : ∀ i < 8, el0ReadByte? (seeReset t) (e.sp - 8#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.g0[19] i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.r19 i (by omega)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      bv_omega
  show siteLdpB (words 41) x41
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 48#64))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 48#64 + 8#64)) (seeReset t)
  rw [ha, show e.sp - 64#64 + 48#64 = e.sp - 16#64 by bv_omega,
    show e.sp - 16#64 + 8#64 = e.sp - 8#64 by bv_omega, rdv_eq l, rdv_eq h]
  have hb : KitLdpPost.baseVal x41.Rn (seeReset t).regs +
      Forms.LoadStore.LdpOffset.offset x41 = e.sp - 16#64 := by
    have ho : Forms.LoadStore.LdpOffset.offset x41 = 48#64 := by decide +kernel
    rw [ho]
    show KitLdpPost.baseVal 31#5 (seeReset t).regs + _ = _
    rw [ha]
    bv_omega
  refine LineCert.siteLdpB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    x41 e.g0[20] e.g0[19] (words 41) B.H hbt (fun _ => ?_)
    ⟨hI.rdd, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · apply spA_of
    show t.regs.SP_EL0.toNat % 16 = 0
    rw [hI.sp]
    show (e.sp - 64#64).toNat % 16 = 0
    bv_omega
  · rw [hb, Push.pair16_le]
    rcases Nat.lt_or_ge i 8 with hi' | hi'
    · rw [l i hi', Push.le_app_lo _ _ i hi']
    · obtain ⟨j, rfl⟩ : ∃ j, i = 8 + j := ⟨i - 8, by omega⟩
      have eq : BitVec.ofNat 64 (8 + j) = 8#64 + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [eq, ← BitVec.add_assoc, show e.sp - 16#64 + 8#64 = e.sp - 8#64 by bv_omega,
        h j (by omega), Push.le_app_hi _ _ j (by omega)]
  · rw [hb]
    exact hI.nl (e.sp - 16#64, 16) (by simp [Ent.loads]) i hi
  · rw [hb]
    bv_omega

omit hP hClean hDraws in
theorem site_42 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 42 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 42) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 42 (seeReset t) := by
  have sp := hok.spLo
  have al := hok.spAl
  have ha : KitLdpPost.baseVal 31#5 (seeReset t).regs = e.sp - 64#64 := hI.sp
  have l : ∀ i < 8, el0ReadByte? (seeReset t) (e.sp - 32#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.g0[22] i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.r22 i (by omega)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      bv_omega
  have h : ∀ i < 8, el0ReadByte? (seeReset t) (e.sp - 24#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.g0[21] i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.r21 i (by omega)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      bv_omega
  show siteLdpB (words 42) x42
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 32#64))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 32#64 + 8#64)) (seeReset t)
  rw [ha, show e.sp - 64#64 + 32#64 = e.sp - 32#64 by bv_omega,
    show e.sp - 32#64 + 8#64 = e.sp - 24#64 by bv_omega, rdv_eq l, rdv_eq h]
  have hb : KitLdpPost.baseVal x42.Rn (seeReset t).regs +
      Forms.LoadStore.LdpOffset.offset x42 = e.sp - 32#64 := by
    have ho : Forms.LoadStore.LdpOffset.offset x42 = 32#64 := by decide +kernel
    rw [ho]
    show KitLdpPost.baseVal 31#5 (seeReset t).regs + _ = _
    rw [ha]
    bv_omega
  refine LineCert.siteLdpB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    x42 e.g0[22] e.g0[21] (words 42) B.H hbt (fun _ => ?_)
    ⟨hI.rdd, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · apply spA_of
    show t.regs.SP_EL0.toNat % 16 = 0
    rw [hI.sp]
    show (e.sp - 64#64).toNat % 16 = 0
    bv_omega
  · rw [hb, Push.pair16_le]
    rcases Nat.lt_or_ge i 8 with hi' | hi'
    · rw [l i hi', Push.le_app_lo _ _ i hi']
    · obtain ⟨j, rfl⟩ : ∃ j, i = 8 + j := ⟨i - 8, by omega⟩
      have eq : BitVec.ofNat 64 (8 + j) = 8#64 + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [eq, ← BitVec.add_assoc, show e.sp - 32#64 + 8#64 = e.sp - 24#64 by bv_omega,
        h j (by omega), Push.le_app_hi _ _ j (by omega)]
  · rw [hb]
    exact hI.nl (e.sp - 32#64, 16) (by simp [Ent.loads]) i hi
  · rw [hb]
    bv_omega

omit hP hClean hDraws in
theorem site_43 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 43 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 43) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 43 (seeReset t) := by
  have sp := hok.spLo
  have al := hok.spAl
  have ha : KitLdpPost.baseVal 31#5 (seeReset t).regs = e.sp - 64#64 := hI.sp
  have l : ∀ i < 8, el0ReadByte? (seeReset t) (e.sp - 48#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.g0[24] i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.r24 i (by omega)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      bv_omega
  have h : ∀ i < 8, el0ReadByte? (seeReset t) (e.sp - 40#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.g0[23] i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.r23 i (by omega)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      bv_omega
  show siteLdpB (words 43) x43
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 16#64))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 16#64 + 8#64)) (seeReset t)
  rw [ha, show e.sp - 64#64 + 16#64 = e.sp - 48#64 by bv_omega,
    show e.sp - 48#64 + 8#64 = e.sp - 40#64 by bv_omega, rdv_eq l, rdv_eq h]
  have hb : KitLdpPost.baseVal x43.Rn (seeReset t).regs +
      Forms.LoadStore.LdpOffset.offset x43 = e.sp - 48#64 := by
    have ho : Forms.LoadStore.LdpOffset.offset x43 = 16#64 := by decide +kernel
    rw [ho]
    show KitLdpPost.baseVal 31#5 (seeReset t).regs + _ = _
    rw [ha]
    bv_omega
  refine LineCert.siteLdpB_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    x43 e.g0[24] e.g0[23] (words 43) B.H hbt (fun _ => ?_)
    ⟨hI.rdd, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · apply spA_of
    show t.regs.SP_EL0.toNat % 16 = 0
    rw [hI.sp]
    show (e.sp - 64#64).toNat % 16 = 0
    bv_omega
  · rw [hb, Push.pair16_le]
    rcases Nat.lt_or_ge i 8 with hi' | hi'
    · rw [l i hi', Push.le_app_lo _ _ i hi']
    · obtain ⟨j, rfl⟩ : ∃ j, i = 8 + j := ⟨i - 8, by omega⟩
      have eq : BitVec.ofNat 64 (8 + j) = 8#64 + BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [eq, ← BitVec.add_assoc, show e.sp - 48#64 + 8#64 = e.sp - 40#64 by bv_omega,
        h j (by omega), Push.le_app_hi _ _ j (by omega)]
  · rw [hb]
    exact hI.nl (e.sp - 48#64, 16) (by simp [Ent.loads]) i hi
  · rw [hb]
    bv_omega

omit hP hClean hDraws in
theorem site_44 (e : Ent) (hok : e.Ok) (s0 t : State) (hI : Inv e s0 44 t)
    {c : Translate.Cfg} {acc : AccessDescriptor} {sF : State}
    (B : Start real invF t c acc (words 44) sF) (hbt : (seeReset t).regs.PSTATE.BTYPE = 0#2) :
    Site 44 (seeReset t) := by
  have sp := hok.spLo
  have al := hok.spAl
  have low : (e.sp - 64#64).toNat + 16 ≤ 2 ^ 55 := by bv_omega
  have ha : KitLdpPost.baseVal 31#5 (seeReset t).regs = e.sp - 64#64 := hI.sp
  have l : ∀ i < 8, el0ReadByte? (seeReset t) (e.sp - 64#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.g0[29] i) := by
    intro i hi
    rw [hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.fp i (by omega)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      bv_omega
  have h : ∀ i < 8, el0ReadByte? (seeReset t) (e.sp - 64#64 + 8#64 + BitVec.ofNat 64 i) =
      some (Push.Ent.le e.g0[30] i) := by
    intro i hi
    rw [show e.sp - 64#64 + 8#64 = e.sp - 56#64 by bv_omega, hI.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.lr i (by omega)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      bv_omega
  show siteLdpPost (words 44) x44
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs))
    (rdv 8 (seeReset t) (KitLdpPost.baseVal 31#5 (seeReset t).regs + 8#64)) (seeReset t)
  rw [ha, rdv_eq l, rdv_eq h]
  have hb : KitLdpPost.baseVal x44.Rn (seeReset t).regs = e.sp - 64#64 := ha
  refine LineCert.siteLdpPost_of_view (inv := invF) (hCL := hCL) (hS4 := hS4)
    x44 e.g0[29] e.g0[30] (words 44) B.H hbt (fun _ => ?_)
    ⟨hI.rdd, fun i hi => ?_, fun i hi => ?_, ?_⟩
  · apply spA_of
    show t.regs.SP_EL0.toNat % 16 = 0
    rw [hI.sp]
    show (e.sp - 64#64).toNat % 16 = 0
    bv_omega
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
    exact hI.nl (e.sp - 64#64, 16) (by simp [Ent.loads]) i hi
  · rw [hb]
    exact low

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
