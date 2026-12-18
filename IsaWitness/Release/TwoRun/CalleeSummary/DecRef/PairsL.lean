/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.MemCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Branch
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid5
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid6
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Pairs
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Avoid6
public import IsaWitness.Release.TwoRun.CalleeSummary.Step.LdpOffF
/-!
# `Release.TwoRun.CalleeSummary.DecRef.PairsL`: the callee-saved register pops (D2309 C3)

`hM41`-`hM43` (`ldp x20, x19, [sp, #48]`, `ldp x22, x21, [sp, #32]`, `ldp x24, x23, [sp, #16]`,
`Step.ldpStepRB`): each pair reads back the entry values the pushes `hM1`-`hM3` stored.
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



open Push (rdv rdv_eq)

theorem Ent.stepV_41 (e : Ent) (W : BitVec 64 → Option (BitVec 8)) : e.stepV 41 W = W := rfl
theorem Ent.stepV_42 (e : Ent) (W : BitVec 64 → Option (BitVec 8)) : e.stepV 42 W = W := rfl
theorem Ent.stepV_43 (e : Ent) (W : BitVec 64 → Option (BitVec 8)) : e.stepV 43 W = W := rfl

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
/-- **Trace step 41** (`ldp x20, x19, [sp, #48]`): the saved `x20`, `x19` back. -/
theorem hM41 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 41 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 42 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 41 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_41
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Alloc.Inv.hops B raw hcyc
  obtain ⟨hpc, hgt, hkV, hrd⟩ := Step.ldpStepRB I hI invF words Site hCL hS4 hP hClean hDraws
    41 x41 (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 48#64))
    (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 48#64 + 8#64)) s t (by decide +kernel)
    enc_41 rfl (by decide +kernel) (by decide) (by decide) (fun u h => h) hR hcyc hInv.rdd hcfg
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ (by rw [hkV.1.1, hInv.sp]; simp [Ent.spAt])
    hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset])
    (fun q hq => ?_)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  · rw [hgt, hInv.gpr]
    have ha : KitLdpPost.baseVal 31#5 (seeReset s).regs = e.sp - 64#64 := hInv.sp
    rw [ha, show e.sp - 64#64 + 48#64 = e.sp - 16#64 by bv_omega,
      show e.sp - 16#64 + 8#64 = e.sp - 8#64 by bv_omega]
    have h1 : rdv 8 (seeReset s) (e.sp - 16#64) = e.g0[20] := by
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
      · exact hok.r20 j hj
      · have := hok.spLo
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
    have h2 : rdv 8 (seeReset s) (e.sp - 8#64) = e.g0[19] := by
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
      · exact hok.r19 j hj
      · have := hok.spLo
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
    rw [h1, h2]
    exact (e.gAt_succ 41).symm
  · rw [hrd q hq.low, hInv.view q hq]
    exact (congrFun ((e.viewAt_succ 41).trans (e.stepV_41 _)) q).symm

/-- **Trace step 42** (`ldp x22, x21, [sp, #32]`): the saved `x22`, `x21` back. -/
theorem hM42 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 42 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 43 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 42 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_42
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Alloc.Inv.hops B raw hcyc
  obtain ⟨hpc, hgt, hkV, hrd⟩ := Step.ldpStepRB I hI invF words Site hCL hS4 hP hClean hDraws
    42 x42 (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 32#64))
    (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 32#64 + 8#64)) s t (by decide +kernel)
    enc_42 rfl (by decide +kernel) (by decide) (by decide) (fun u h => h) hR hcyc hInv.rdd hcfg
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ (by rw [hkV.1.1, hInv.sp]; simp [Ent.spAt])
    hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset])
    (fun q hq => ?_)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  · rw [hgt, hInv.gpr]
    have ha : KitLdpPost.baseVal 31#5 (seeReset s).regs = e.sp - 64#64 := hInv.sp
    rw [ha, show e.sp - 64#64 + 32#64 = e.sp - 32#64 by bv_omega,
      show e.sp - 32#64 + 8#64 = e.sp - 24#64 by bv_omega]
    have h1 : rdv 8 (seeReset s) (e.sp - 32#64) = e.g0[22] := by
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
      · exact hok.r22 j hj
      · have := hok.spLo
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
    have h2 : rdv 8 (seeReset s) (e.sp - 24#64) = e.g0[21] := by
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
      · exact hok.r21 j hj
      · have := hok.spLo
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
    rw [h1, h2]
    exact (e.gAt_succ 42).symm
  · rw [hrd q hq.low, hInv.view q hq]
    exact (congrFun ((e.viewAt_succ 42).trans (e.stepV_42 _)) q).symm

/-- **Trace step 43** (`ldp x24, x23, [sp, #16]`): the saved `x24`, `x23` back. -/
theorem hM43 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 43 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 44 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 43 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_43
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Alloc.Inv.hops B raw hcyc
  obtain ⟨hpc, hgt, hkV, hrd⟩ := Step.ldpStepRB I hI invF words Site hCL hS4 hP hClean hDraws
    43 x43 (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 16#64))
    (fun u => rdv 8 u (KitLdpPost.baseVal 31#5 u.regs + 16#64 + 8#64)) s t (by decide +kernel)
    enc_43 rfl (by decide +kernel) (by decide) (by decide) (fun u h => h) hR hcyc hInv.rdd hcfg
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ (by rw [hkV.1.1, hInv.sp]; simp [Ent.spAt])
    hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset])
    (fun q hq => ?_)
    (Conds.off (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  · rw [hgt, hInv.gpr]
    have ha : KitLdpPost.baseVal 31#5 (seeReset s).regs = e.sp - 64#64 := hInv.sp
    rw [ha, show e.sp - 64#64 + 16#64 = e.sp - 48#64 by bv_omega,
      show e.sp - 48#64 + 8#64 = e.sp - 40#64 by bv_omega]
    have h1 : rdv 8 (seeReset s) (e.sp - 48#64) = e.g0[24] := by
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
      · exact hok.r24 j hj
      · have := hok.spLo
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
    have h2 : rdv 8 (seeReset s) (e.sp - 40#64) = e.g0[23] := by
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
      · exact hok.r23 j hj
      · have := hok.spLo
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
    rw [h1, h2]
    exact (e.gAt_succ 43).symm
  · rw [hrd q hq.low, hInv.view q hq]
    exact (congrFun ((e.viewAt_succ 43).trans (e.stepV_43 _)) q).symm

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.DecRef
