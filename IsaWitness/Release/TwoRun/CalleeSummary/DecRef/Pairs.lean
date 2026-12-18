/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.MemCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Branch
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid5
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid6
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Stores
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid7
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid0
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.StpOffF
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.HM4
/-!
# `Release.TwoRun.CalleeSummary.DecRef.Pairs`: the Local trace's frame pushes and the last pop

`hM0` (`stp x29, x30, [sp, #-64]!`), `hM1`-`hM3` (`stp` of `x24, x23` / `x22, x21` / `x20, x19`
at `sp + 16/32/48`, `Step.stpOffStepF`), `hM44` (`ldp x29, x30, [sp], #64`).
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



theorem Ent.stepV_44 (e : Ent) (W : BitVec 64 → Option (BitVec 8)) : e.stepV 44 W = W := rfl


open Push (rdv rdv_eq)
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
/-- **Trace step 0** (`stp x29, x30, [sp, #-64]!`). -/
theorem hM0 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 0 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 1 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 0 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_0
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Alloc.Inv.hops B raw hcyc
  have hva : KitLdpPost.baseVal x0.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset x0 = e.sp - 64#64 := by
    have ho : IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset x0 =
        0xffffffffffffffc0#64 := by decide +kernel
    rw [ho]
    show s.regs.SP_EL0 + _ = _
    rw [hInv.sp]
    show e.sp + _ = _
    bv_omega
  have hna : KitMem.WriteNoAlias (seeReset s) (KitLdpPost.baseVal x0.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.offset x0)
      (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) := by
    rw [hva, Push.pbytes2_64]; exact hInv.wna (e.sp - 64#64, 16) (by simp [Ent.stores])
  obtain ⟨hpc, hgt, hspt, hfr, hrb⟩ := Step.stpPreStepF I hI invF words Site hCL hS4 hP hClean
    hDraws 0 x0 s t (by decide +kernel) enc_0 rfl (by decide) (fun u h => h) hR hcyc
    hInv.rdd hna hcfg
  have hk := Step.stpPreKeep I hI invF words Site hCL hS4 hP hClean hDraws 0 x0 s t
    (by decide +kernel) enc_0 rfl (by decide) (fun u h => h) hR hcyc
  rw [hva] at hfr hrb
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ ?_ hk.2.2.2.2.1 hk.2.2.2.2.2 (fun q hq hnf => by
      rw [hfr q hq (by rw [Push.pbytes2_64]; exact hnf (e.sp - 64#64, 16) (by simp [Ent.stores])),
        Step.el0ReadByte_seeReset])
    (fun q hq => ?_)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  · rw [hgt, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), hInv.gpr]; rfl
  · rw [hspt, ite_eq_left_of_eq_true _ _ (eq_true (by decide)), hva]; rfl
  · show _ = Push.Ent.wr e.V (e.sp - 64#64) 16 (Push.Ent.le (e.g0[30] ++ e.g0[29])) q
    unfold Push.Ent.wr
    by_cases h : (q - (e.sp - 64#64)).toNat < 16
    · simp only [h, ↓reduceIte]
      have hq' : q = e.sp - 64#64 + BitVec.ofNat 64 (q - (e.sp - 64#64)).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        bv_omega
      conv => lhs; rw [hq']
      rw [hrb _ (by rw [Push.pbytes2_64]; exact h), Push.stp_byte _ _ _ h,
        Push.sdv _ _ (by decide), Push.sdv _ _ (by decide), hInv.gpr]
      rfl
    · simp only [h, ↓reduceIte]
      rw [hfr q hq.low (fun hf => h ((Push.Ent.lt_iff_inFoot (by decide)).mpr
        (e.inFootX_of_inFoot hok (r := (e.sp - 64#64, 16)) (by simp [Ent.stores]) hq
          (by rw [← Push.pbytes2_64]; exact hf)))), hInv.view q hq]
      rfl

/-- **Trace step 1** (`stp x24, x23, [sp, #16]`). -/
theorem hM1 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 1 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 2 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 1 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_1
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Alloc.Inv.hops B raw hcyc
  have hva : KitLdpPost.baseVal x1.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x1 = e.sp - 48#64 := by
    have ho : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x1 = 16#64 := by
      decide +kernel
    rw [ho]
    show s.regs.SP_EL0 + _ = _
    rw [hInv.sp]
    show e.sp - 64#64 + _ = _
    bv_omega
  have hna : KitMem.WriteNoAlias (seeReset s) (KitLdpPost.baseVal x1.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x1)
      (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) := by
    rw [hva, Push.pbytes2_64]; exact hInv.wna (e.sp - 48#64, 16) (by simp [Ent.stores])
  obtain ⟨hpc, hgt, hspt, hfr, hrb⟩ := Step.stpOffStepF I hI invF words Site hCL hS4 hP hClean
    hDraws 1 x1 s t (by decide +kernel) enc_1 rfl (by decide) (fun u h => h) hR hcyc
    hInv.rdd hna hcfg
  have hk := Step.stpOffKeep I hI invF words Site hCL hS4 hP hClean hDraws 1 x1 s t
    (by decide +kernel) enc_1 rfl (by decide) (fun u h => h) hR hcyc
  rw [hva] at hfr hrb
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ ?_ hk.2.2.2.2.1 hk.2.2.2.2.2 (fun q hq hnf => by
      rw [hfr q hq (by rw [Push.pbytes2_64]; exact hnf (e.sp - 48#64, 16) (by simp [Ent.stores])),
        Step.el0ReadByte_seeReset])
    (fun q hq => ?_)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  · rw [hgt, hInv.gpr]; rfl
  · rw [hspt, hInv.sp]; simp [Ent.spAt]
  · show _ = Push.Ent.wr (e.viewAt 1) (e.sp - 48#64) 16
      (Push.Ent.le (e.g0[23] ++ e.g0[24])) q
    unfold Push.Ent.wr
    by_cases h : (q - (e.sp - 48#64)).toNat < 16
    · simp only [h, ↓reduceIte]
      have hq' : q = e.sp - 48#64 + BitVec.ofNat 64 (q - (e.sp - 48#64)).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        bv_omega
      conv => lhs; rw [hq']
      rw [hrb _ (by rw [Push.pbytes2_64]; exact h), Push.stp_byte _ _ _ h,
        Push.sdv _ _ (by decide), Push.sdv _ _ (by decide), hInv.gpr]
      rfl
    · simp only [h, ↓reduceIte]
      rw [hfr q hq.low (fun hf => h ((Push.Ent.lt_iff_inFoot (by decide)).mpr
        (e.inFootX_of_inFoot hok (r := (e.sp - 48#64, 16)) (by simp [Ent.stores]) hq
          (by rw [← Push.pbytes2_64]; exact hf)))), hInv.view q hq]

/-- **Trace step 2** (`stp x22, x21, [sp, #32]`). -/
theorem hM2 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 2 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 3 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 2 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_2
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Alloc.Inv.hops B raw hcyc
  have hva : KitLdpPost.baseVal x2.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x2 = e.sp - 32#64 := by
    have ho : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x2 = 32#64 := by
      decide +kernel
    rw [ho]
    show s.regs.SP_EL0 + _ = _
    rw [hInv.sp]
    show e.sp - 64#64 + _ = _
    bv_omega
  have hna : KitMem.WriteNoAlias (seeReset s) (KitLdpPost.baseVal x2.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x2)
      (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) := by
    rw [hva, Push.pbytes2_64]; exact hInv.wna (e.sp - 32#64, 16) (by simp [Ent.stores])
  obtain ⟨hpc, hgt, hspt, hfr, hrb⟩ := Step.stpOffStepF I hI invF words Site hCL hS4 hP hClean
    hDraws 2 x2 s t (by decide +kernel) enc_2 rfl (by decide) (fun u h => h) hR hcyc
    hInv.rdd hna hcfg
  have hk := Step.stpOffKeep I hI invF words Site hCL hS4 hP hClean hDraws 2 x2 s t
    (by decide +kernel) enc_2 rfl (by decide) (fun u h => h) hR hcyc
  rw [hva] at hfr hrb
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ ?_ hk.2.2.2.2.1 hk.2.2.2.2.2 (fun q hq hnf => by
      rw [hfr q hq (by rw [Push.pbytes2_64]; exact hnf (e.sp - 32#64, 16) (by simp [Ent.stores])),
        Step.el0ReadByte_seeReset])
    (fun q hq => ?_)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  · rw [hgt, hInv.gpr]; rfl
  · rw [hspt, hInv.sp]; simp [Ent.spAt]
  · show _ = Push.Ent.wr (e.viewAt 2) (e.sp - 32#64) 16
      (Push.Ent.le (e.g0[21] ++ e.g0[22])) q
    unfold Push.Ent.wr
    by_cases h : (q - (e.sp - 32#64)).toNat < 16
    · simp only [h, ↓reduceIte]
      have hq' : q = e.sp - 32#64 + BitVec.ofNat 64 (q - (e.sp - 32#64)).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        bv_omega
      conv => lhs; rw [hq']
      rw [hrb _ (by rw [Push.pbytes2_64]; exact h), Push.stp_byte _ _ _ h,
        Push.sdv _ _ (by decide), Push.sdv _ _ (by decide), hInv.gpr]
      rfl
    · simp only [h, ↓reduceIte]
      rw [hfr q hq.low (fun hf => h ((Push.Ent.lt_iff_inFoot (by decide)).mpr
        (e.inFootX_of_inFoot hok (r := (e.sp - 32#64, 16)) (by simp [Ent.stores]) hq
          (by rw [← Push.pbytes2_64]; exact hf)))), hInv.view q hq]

/-- **Trace step 3** (`stp x20, x19, [sp, #48]`). -/
theorem hM3 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 3 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 4 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 3 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_3
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Alloc.Inv.hops B raw hcyc
  have hva : KitLdpPost.baseVal x3.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x3 = e.sp - 16#64 := by
    have ho : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x3 = 48#64 := by
      decide +kernel
    rw [ho]
    show s.regs.SP_EL0 + _ = _
    rw [hInv.sp]
    show e.sp - 64#64 + _ = _
    bv_omega
  have hna : KitMem.WriteNoAlias (seeReset s) (KitLdpPost.baseVal x3.Rn s.regs +
      IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.offset x3)
      (IsaWitness.Forms.Impl.LdstKit.pbytes2 64) := by
    rw [hva, Push.pbytes2_64]; exact hInv.wna (e.sp - 16#64, 16) (by simp [Ent.stores])
  obtain ⟨hpc, hgt, hspt, hfr, hrb⟩ := Step.stpOffStepF I hI invF words Site hCL hS4 hP hClean
    hDraws 3 x3 s t (by decide +kernel) enc_3 rfl (by decide) (fun u h => h) hR hcyc
    hInv.rdd hna hcfg
  have hk := Step.stpOffKeep I hI invF words Site hCL hS4 hP hClean hDraws 3 x3 s t
    (by decide +kernel) enc_3 rfl (by decide) (fun u h => h) hR hcyc
  rw [hva] at hfr hrb
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ ?_ hk.2.2.2.2.1 hk.2.2.2.2.2 (fun q hq hnf => by
      rw [hfr q hq (by rw [Push.pbytes2_64]; exact hnf (e.sp - 16#64, 16) (by simp [Ent.stores])),
        Step.el0ReadByte_seeReset])
    (fun q hq => ?_)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  · rw [hgt, hInv.gpr]; rfl
  · rw [hspt, hInv.sp]; simp [Ent.spAt]
  · show _ = Push.Ent.wr (e.viewAt 3) (e.sp - 16#64) 16
      (Push.Ent.le (e.g0[19] ++ e.g0[20])) q
    unfold Push.Ent.wr
    by_cases h : (q - (e.sp - 16#64)).toNat < 16
    · simp only [h, ↓reduceIte]
      have hq' : q = e.sp - 16#64 + BitVec.ofNat 64 (q - (e.sp - 16#64)).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        bv_omega
      conv => lhs; rw [hq']
      rw [hrb _ (by rw [Push.pbytes2_64]; exact h), Push.stp_byte _ _ _ h,
        Push.sdv _ _ (by decide), Push.sdv _ _ (by decide), hInv.gpr]
      rfl
    · simp only [h, ↓reduceIte]
      rw [hfr q hq.low (fun hf => h ((Push.Ent.lt_iff_inFoot (by decide)).mpr
        (e.inFootX_of_inFoot hok (r := (e.sp - 16#64, 16)) (by simp [Ent.stores]) hq
          (by rw [← Push.pbytes2_64]; exact hf)))), hInv.view q hq]

/-- **Trace step 44** (`ldp x29, x30, [sp], #64`): the caller's frame and link back. -/
theorem hM44 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 44 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 45 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 44 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_44
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Alloc.Inv.hops B raw hcyc
  obtain ⟨hpc, hgt, hspt, hrd⟩ := Step.ldpPostStepR I hI invF words Site hCL hS4 hP hClean
    hDraws 44 x44 (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs))
    (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 8#64)) s t (by decide +kernel) enc_44
    rfl (by decide) (by decide) (by decide) (by decide) (fun u h => h) hR hcyc hInv.rdd hcfg
  have hk := Step.ldpPostKeep I hI invF words Site hCL hS4 hP hClean hDraws 44 x44
    (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs))
    (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 8#64)) s t (by decide +kernel) enc_44
    rfl (by decide) (by decide) (fun u h => h) hR hcyc
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ ?_ hk.2.2.2.2.1 hk.2.2.2.2.2
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset])
    (fun q hq => ?_)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  · rw [hgt, ite_eq_left_of_eq_true _ _ (eq_true (by decide)), hInv.gpr]
    have ha : KitLdpPost.baseVal 31#5 (seeReset s).regs = e.sp - 64#64 := hInv.sp
    rw [ha]
    have h1 : rdv 8 (seeReset s) (e.sp - 64#64) = e.g0[29] := by
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
      · exact hok.fp j hj
      · have := hok.spLo
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
    have h2 : rdv 8 (seeReset s) (e.sp - 64#64 + 8#64) = e.g0[30] := by
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
      · have h := hok.lr j hj
        rw [show e.sp - 64#64 + 8#64 = e.sp - 56#64 by bv_omega]
        exact h
      · have := hok.spLo
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
    rw [h1, h2]
    exact (e.gAt_succ 44).symm
  · have ho : IsaWitness.Forms.Impl.Forms.LoadStore.LdpPost.offset x44 = 64#64 := by
      decide +kernel
    rw [hspt, ite_eq_left_of_eq_true _ _ (eq_true (by decide)), ho]
    show s.regs.SP_EL0 + 64#64 = _
    rw [hInv.sp]
    show e.sp - 64#64 + 64#64 = e.sp
    bv_omega
  · rw [hrd q hq.low, hInv.view q hq]
    exact (congrFun ((e.viewAt_succ 44).trans (e.stepV_44 _)) q).symm

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
