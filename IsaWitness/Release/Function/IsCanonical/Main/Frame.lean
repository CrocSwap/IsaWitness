/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Main.RegCycle
public import IsaWitness.Release.Function.IsCanonical.Avoid3
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.HM4
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Cases
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.Store
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.StpOffF
/-!
# `Release.Function.IsCanonical.Main.Frame`: segment A's frame (D2496 Ph1 I2)

Steps 13-16 (words 15-18): `stp x29, x30, [sp, #-64]!` (`Step.stpPreStepF`), `str x23, [sp, #16]`
(`hM_st`, Alloc's), `stp x22, x21, [sp, #32]` and `stp x20, x19, [sp, #48]`
(`Step.stpOffStepF`). Each writes its slot of the trajectory view (`Ent.stepV`).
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


open Push (pbytes2_64 stp_byte sdv)

/-- Word 16's program: `str x23, [sp, #16]`. -/
theorem prog_16 : IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.execSpec.prog x16 =
    IsaWitness.Forms.Impl.LdstKit.storeUProg 64 31#5 23#5 16#64 := rfl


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

/-- **A single store keeps the invariant** given the trajectory's write (Alloc's `hM_st`). -/
theorem hM_st (e : Ent) (hok : e.Ok) (s0 s t : State) (k : Nat) (hInv : Inv e s0 k s)
    (hR : Ready I hI (real := real) invF words Site k (seeReset s))
    (hav : FormAvoidsOkPL @scallPT userPcall invF
      (IsaWitness.Release.Export.S3RebuildCfg.rebuildAvoid ++ btLocs) (words k))
    (hcyc : UserCycle real invF s t)
    {f : Form} (D : FormData f)
    (hdata : IsaWitness.Forms.Export.Inventory.fullData f = some D)
    (hcf : classifyForm (words k) = some f)
    (E : IsaWitness.Forms.Impl.BtiStep.ExecSpec D.Fields) (see : Int) (ks : List Nat)
    (hc : D.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks) (x : D.Fields)
    (hx : D.encode x = words k)
    (dsz : Nat) (Rn Rt : BitVec 5) (off : BitVec 64)
    (hE : E.prog x = IsaWitness.Forms.Impl.LdstKit.storeUProg dsz Rn Rt off)
    (hsl : ∀ u, Site k u → siteStoreUB (words k) see dsz Rn off u)
    (va : BitVec 64) (fb : Nat → BitVec 8) (hva : KitStore.storeVAB Rn off s.regs = va)
    (hmem : (va, IsaWitness.Forms.Impl.LdstKit.dbytes dsz) ∈ e.stores)
    (hn : IsaWitness.Forms.Impl.LdstKit.dbytes dsz ≤ 2 ^ 64)
    (hbytes : ∀ j < IsaWitness.Forms.Impl.LdstKit.dbytes dsz,
      (Sail.BitVec.castWidth (m := IsaWitness.Forms.Impl.LdstKit.dbytes dsz * 8)
        (IsaWitness.Forms.Impl.LdstKit.storeData dsz Rt s.regs)).extractLsb' (8 * j) 8 = fb j)
    (hg : e.gAt (k + 1) = e.gAt k) (hsp : e.spAt (k + 1) = e.spAt k)
    (hk12 : k + 1 ≠ 12) (hview : ∀ q, e.viewAt (k + 1) q =
      Push.Ent.wr (e.viewAt k) va (IsaWitness.Forms.Impl.LdstKit.dbytes dsz) fb q) :
    t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 (k + 1) t := by
  subst hva
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site k s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B (raw_of B hav' hcyc) hcyc
  obtain ⟨hpc, hgt, hkV, hfr, hrb⟩ := Step.storeStepB I hI invF words Site hCL hS4 hP hClean
    hDraws k D hdata hcf E see ks hc x hx dsz Rn Rt off hE hsl s t hR hcyc hInv.rdd
    (hInv.wna _ hmem) hcfg
  refine ⟨hpc, Inv.next hok hInv B (raw_of B hav' hcyc) hcyc (by rw [hgt, hInv.gpr, hg])
    (by rw [hkV.1.1, hInv.sp, hsp]) hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q hq => ?_)
    (fun q hq hnf => by rw [hfr q hq (hnf _ hmem), Step.el0ReadByte_seeReset])
    (fun h => absurd h hk12)⟩
  rw [hview]
  unfold Push.Ent.wr
  by_cases h :
      (q - KitStore.storeVAB Rn off s.regs).toNat < IsaWitness.Forms.Impl.LdstKit.dbytes dsz
  · simp only [h, ↓reduceIte]
    have hq' : q = KitStore.storeVAB Rn off s.regs +
        BitVec.ofNat 64 (q - KitStore.storeVAB Rn off s.regs).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    conv => lhs; rw [hq']
    rw [hrb _ h, hbytes _ h]
  · simp only [h, ↓reduceIte]
    rw [hfr q hq.low
      (fun hf => h ((Push.Ent.lt_iff_inFoot hn).mpr (e.inFootX_of_inFoot hok hmem hq hf))),
      hInv.view q hq]


/-- **Trace step 13** (`stp x29, x30, [sp, #-64]!`, word 15: the frame). -/
theorem hM13 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 13 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 14 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 13 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_15
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  have hva : KitLdpPost.baseVal x15.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset x15 = e.sp - 64#64 := by
    have ho : IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset x15 =
        0xffffffffffffffc0#64 := by decide +kernel
    rw [ho]
    show s.regs.SP_EL0 + _ = _
    rw [hInv.sp]
    show e.sp + _ = _
    bv_omega
  have hna : KitMem.WriteNoAlias (seeReset s) (KitLdpPost.baseVal x15.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset x15)
      (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) := by
    rw [hva, pbytes2_64]; exact hInv.wna (e.sp - 64#64, 16) (by simp [Ent.stores])
  obtain ⟨hpc, hgt, hspt, hfr, hrb⟩ := Step.stpPreStepF I hI invF words Site hCL hS4 hP hClean
    hDraws 13 x15 s t (by decide +kernel) enc_15 rfl (by decide) (fun u h => h) hR hcyc
    hInv.rdd hna hcfg
  have hk := Step.stpPreKeep I hI invF words Site hCL hS4 hP hClean hDraws 13 x15 s t
    (by decide +kernel) enc_15 rfl (by decide) (fun u h => h) hR hcyc
  rw [hva] at hfr hrb
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ ?_ hk.2.2.2.2.1 hk.2.2.2.2.2 (fun q hq => ?_)
    (fun q hq hnf => by
      rw [hfr q hq (by rw [pbytes2_64]; exact hnf (e.sp - 64#64, 16) (by simp [Ent.stores])),
        Step.el0ReadByte_seeReset]) (fun h => absurd h (by decide))⟩
  · rw [hgt, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), hInv.gpr]; rfl
  · rw [hspt, ite_eq_left_of_eq_true _ _ (eq_true (by decide)), hva]; rfl
  · rw [show e.viewAt 14 = Push.Ent.wr (e.viewAt 13) (e.sp - 64#64) 16
        (Push.Ent.le (e.g0[30] ++ e.g0[29])) from rfl, e.viewAt_pre 13 (by decide)]
    unfold Push.Ent.wr
    by_cases h : (q - (e.sp - 64#64)).toNat < 16
    · simp only [h, ↓reduceIte]
      have hq' : q = e.sp - 64#64 + BitVec.ofNat 64 (q - (e.sp - 64#64)).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        bv_omega
      conv => lhs; rw [hq']
      have d1 : IsaWitness.Forms.Impl.LdstKit.storeData 64 x15.Rt s.regs = e.g0[29] := by
        rw [sdv _ _ (by decide)]; exact (congrArg (·[29]) hInv.gpr).trans (e.g13_29)
      have d2 : IsaWitness.Forms.Impl.LdstKit.storeData 64 x15.Rt2 s.regs = e.g0[30] := by
        rw [sdv _ _ (by decide)]; exact (congrArg (·[30]) hInv.gpr).trans (e.g13_30)
      rw [hrb _ (by rw [pbytes2_64]; exact h), stp_byte _ _ _ h, d1, d2]
    · simp only [h, ↓reduceIte]
      rw [hfr q hq.low (fun hf => h ((Push.Ent.lt_iff_inFoot (by decide)).mpr
        (e.inFootX_of_inFoot hok (r := (e.sp - 64#64, 16)) (by simp [Ent.stores]) hq
          (by rw [← pbytes2_64]; exact hf)))), hInv.view q hq, e.viewAt_pre 13 (by decide)]

/-- **Trace step 14** (`str x23, [sp, #16]`, word 16). -/
theorem hM14 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 14 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 15 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ks, hc⟩ := Push.cases_str
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  refine hM_st I hI hCL hS4 hP hClean hDraws e hok s0 s t 14 hInv hR hav_16 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc x16
    enc_16 64 31#5 23#5 16#64 prog_16 (fun u h => h) (e.sp - 48#64)
    (Push.Ent.le e.g0[23]) ?_ (by rw [db]; simp [Ent.stores]) (by rw [db]; decide)
    ?_ rfl rfl (by decide) (fun q => by rw [db]; rfl)
  · show s.regs.SP_EL0 + 16#64 = _
    rw [hInv.sp]
    show e.sp - 64#64 + 16#64 = _
    bv_omega
  · intro j hj
    have hv := e.g14_23
    rw [← hInv.gpr] at hv
    simp [IsaWitness.Forms.Impl.LdstKit.storeData]
    rw [hv]
    rfl

/-- **Trace step 15** (`stp x22, x21, [sp, #32]`, word 17). -/
theorem hM15 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 15 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 16 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 15 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_17
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  have hva : KitLdpPost.baseVal x17.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x17 = e.sp - 32#64 := by
    have ho : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x17 = 32#64 := by
      decide +kernel
    rw [ho]
    show s.regs.SP_EL0 + _ = _
    rw [hInv.sp]
    show e.sp - 64#64 + _ = _
    bv_omega
  have hna : KitMem.WriteNoAlias (seeReset s) (KitLdpPost.baseVal x17.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x17)
      (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) := by
    rw [hva, pbytes2_64]; exact hInv.wna (e.sp - 32#64, 16) (by simp [Ent.stores])
  obtain ⟨hpc, hgt, hspt, hfr, hrb⟩ := Step.stpOffStepF I hI invF words Site hCL hS4 hP hClean
    hDraws 15 x17 s t (by decide +kernel) enc_17 rfl (by decide) (fun u h => h) hR hcyc
    hInv.rdd hna hcfg
  have hk := Step.stpOffKeep I hI invF words Site hCL hS4 hP hClean hDraws 15 x17 s t
    (by decide +kernel) enc_17 rfl (by decide) (fun u h => h) hR hcyc
  rw [hva] at hfr hrb
  have hv22 := e.g15_22
  have hv21 := e.g15_21
  rw [← hInv.gpr] at hv22 hv21
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ ?_ hk.2.2.2.2.1 hk.2.2.2.2.2 (fun q hq => ?_)
    (fun q hq hnf => by
      rw [hfr q hq (by rw [pbytes2_64]; exact hnf (e.sp - 32#64, 16) (by simp [Ent.stores])),
        Step.el0ReadByte_seeReset]) (fun h => absurd h (by decide))⟩
  · rw [hgt, hInv.gpr]; rfl
  · rw [hspt, hInv.sp]; rfl
  · show _ = Push.Ent.wr (e.viewAt 15) (e.sp - 32#64) 16 (Push.Ent.le (e.g0[21] ++ e.g0[22])) q
    unfold Push.Ent.wr
    by_cases h : (q - (e.sp - 32#64)).toNat < 16
    · simp only [h, ↓reduceIte]
      have hq' : q = e.sp - 32#64 + BitVec.ofNat 64 (q - (e.sp - 32#64)).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        bv_omega
      conv => lhs; rw [hq']
      have d1 : IsaWitness.Forms.Impl.LdstKit.storeData 64 x17.Rt s.regs = e.g0[22] := by
        rw [sdv _ _ (by decide)]; exact hv22
      have d2 : IsaWitness.Forms.Impl.LdstKit.storeData 64 x17.Rt2 s.regs = e.g0[21] := by
        rw [sdv _ _ (by decide)]; exact hv21
      rw [hrb _ (by rw [pbytes2_64]; exact h), stp_byte _ _ _ h, d1, d2]
    · simp only [h, ↓reduceIte]
      rw [hfr q hq.low (fun hf => h ((Push.Ent.lt_iff_inFoot (by decide)).mpr
        (e.inFootX_of_inFoot hok (r := (e.sp - 32#64, 16)) (by simp [Ent.stores]) hq
          (by rw [← pbytes2_64]; exact hf)))), hInv.view q hq]

/-- **Trace step 16** (`stp x20, x19, [sp, #48]`, word 18). -/
theorem hM16 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 16 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 17 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 16 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_18
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  have hva : KitLdpPost.baseVal x18.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x18 = e.sp - 16#64 := by
    have ho : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x18 = 48#64 := by
      decide +kernel
    rw [ho]
    show s.regs.SP_EL0 + _ = _
    rw [hInv.sp]
    show e.sp - 64#64 + _ = _
    bv_omega
  have hna : KitMem.WriteNoAlias (seeReset s) (KitLdpPost.baseVal x18.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x18)
      (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) := by
    rw [hva, pbytes2_64]; exact hInv.wna (e.sp - 16#64, 16) (by simp [Ent.stores])
  obtain ⟨hpc, hgt, hspt, hfr, hrb⟩ := Step.stpOffStepF I hI invF words Site hCL hS4 hP hClean
    hDraws 16 x18 s t (by decide +kernel) enc_18 rfl (by decide) (fun u h => h) hR hcyc
    hInv.rdd hna hcfg
  have hk := Step.stpOffKeep I hI invF words Site hCL hS4 hP hClean hDraws 16 x18 s t
    (by decide +kernel) enc_18 rfl (by decide) (fun u h => h) hR hcyc
  rw [hva] at hfr hrb
  have hv20 := e.g16_20
  have hv19 := e.g16_19
  rw [← hInv.gpr] at hv20 hv19
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ ?_ hk.2.2.2.2.1 hk.2.2.2.2.2 (fun q hq => ?_)
    (fun q hq hnf => by
      rw [hfr q hq (by rw [pbytes2_64]; exact hnf (e.sp - 16#64, 16) (by simp [Ent.stores])),
        Step.el0ReadByte_seeReset]) (fun h => absurd h (by decide))⟩
  · rw [hgt, hInv.gpr]; rfl
  · rw [hspt, hInv.sp]; rfl
  · show _ = Push.Ent.wr (e.viewAt 16) (e.sp - 16#64) 16 (Push.Ent.le (e.g0[19] ++ e.g0[20])) q
    unfold Push.Ent.wr
    by_cases h : (q - (e.sp - 16#64)).toNat < 16
    · simp only [h, ↓reduceIte]
      have hq' : q = e.sp - 16#64 + BitVec.ofNat 64 (q - (e.sp - 16#64)).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        bv_omega
      conv => lhs; rw [hq']
      have d1 : IsaWitness.Forms.Impl.LdstKit.storeData 64 x18.Rt s.regs = e.g0[20] := by
        rw [sdv _ _ (by decide)]; exact hv20
      have d2 : IsaWitness.Forms.Impl.LdstKit.storeData 64 x18.Rt2 s.regs = e.g0[19] := by
        rw [sdv _ _ (by decide)]; exact hv19
      rw [hrb _ (by rw [pbytes2_64]; exact h), stp_byte _ _ _ h, d1, d2]
    · simp only [h, ↓reduceIte]
      rw [hfr q hq.low (fun hf => h ((Push.Ent.lt_iff_inFoot (by decide)).mpr
        (e.inFootX_of_inFoot hok (r := (e.sp - 16#64, 16)) (by simp [Ent.stores]) hq
          (by rw [← pbytes2_64]; exact hf)))), hInv.view q hq]

end HM

end IsaWitness.Release.Function.IsCanonical.Main
