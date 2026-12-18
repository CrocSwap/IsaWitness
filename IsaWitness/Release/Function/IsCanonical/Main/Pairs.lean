/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Main.RegCycle
public import IsaWitness.Release.Function.IsCanonical.Pairs
public import IsaWitness.Release.Function.IsCanonical.Avoid0
public import IsaWitness.Release.Function.IsCanonical.Avoid1
/-!
# `Release.Function.IsCanonical.Main.Pairs`: the early exit's limb-pair loads (D2496 Ph1)

Steps 0, 1, 2 and 6, `ldp xT, xT2, [x0, #off]`: `Step.ldpStepR` at the LDP site, the base `X0` is
the object, and the two limb slots read from the trajectory view are the entry's (`Ent.Ok`).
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
open Push (rdv rdv_eq)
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
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws


/-- **Trace step 0** (`ldp`, limb slots at `X0 + 8`). -/
theorem hM0 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 0 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 1 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 0 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_0
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  obtain ⟨hpc, hgt, hkV, hrd⟩ := Step.ldpStepR I hI invF words Site hCL hS4 hP hClean hDraws 0
    x0 (fun u => rdv 8 u (KitLdpPost.baseVal 0#5 u.regs + 8#64))
    (fun u => rdv 8 u (KitLdpPost.baseVal 0#5 u.regs + 8#64 + 8#64)) s t (by decide +kernel) enc_0
        rfl
    (by decide) (by decide) (by decide) (by decide) (fun u h => h) hR hcyc hInv.rdd hcfg
  have lo := hok.aLo
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ (by rw [hkV.1.1, hInv.sp]; rfl)
    hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q hq => ?_)
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset]) (fun h => absurd h (by decide))⟩
  · rw [hgt, hInv.gpr]
    have ha : KitLdpPost.baseVal 0#5 (seeReset s).regs = e.a := by
      rw [Step.baseVal_rd64 (by decide)]
      show s.regs.gpr[0] = _
      rw [hInv.gpr, e.g0_0]
    rw [ha]
    have h1 : rdv 8 (seeReset s) (e.a + 8#64) = e.l0 := by
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
      · exact hok.r0 j hj
      · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
    have h2 : rdv 8 (seeReset s) (e.a + 8#64 + 8#64) = e.l1 := by
      rw [show e.a + 8#64 + 8#64 = e.a + 16#64 by rw [BitVec.add_assoc]; rfl]
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
      · exact hok.r1 j hj
      · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
    rw [h1, h2]
    rfl
  · rw [hrd q hq.low, hInv.view q hq]
    rfl

/-- **Trace step 1** (`ldp`, limb slots at `X0 + 24`). -/
theorem hM1 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 1 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 2 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 1 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_1
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  obtain ⟨hpc, hgt, hkV, hrd⟩ := Step.ldpStepR I hI invF words Site hCL hS4 hP hClean hDraws 1
    x1 (fun u => rdv 8 u (KitLdpPost.baseVal 0#5 u.regs + 24#64))
    (fun u => rdv 8 u (KitLdpPost.baseVal 0#5 u.regs + 24#64 + 8#64)) s t (by decide +kernel) enc_1
        rfl
    (by decide) (by decide) (by decide) (by decide) (fun u h => h) hR hcyc hInv.rdd hcfg
  have lo := hok.aLo
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ (by rw [hkV.1.1, hInv.sp]; rfl)
    hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q hq => ?_)
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset]) (fun h => absurd h (by decide))⟩
  · rw [hgt, hInv.gpr]
    have ha : KitLdpPost.baseVal 0#5 (seeReset s).regs = e.a := by
      rw [Step.baseVal_rd64 (by decide)]
      show s.regs.gpr[0] = _
      rw [hInv.gpr, e.g1_0]
    rw [ha]
    have h1 : rdv 8 (seeReset s) (e.a + 24#64) = e.l2 := by
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
      · exact hok.r2 j hj
      · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
    have h2 : rdv 8 (seeReset s) (e.a + 24#64 + 8#64) = e.l3 := by
      rw [show e.a + 24#64 + 8#64 = e.a + 32#64 by rw [BitVec.add_assoc]; rfl]
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
      · exact hok.r3 j hj
      · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
    rw [h1, h2]
    rfl
  · rw [hrd q hq.low, hInv.view q hq]
    rfl

/-- **Trace step 2** (`ldp`, limb slots at `X0 + 40`). -/
theorem hM2 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 2 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 3 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 2 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_2
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  obtain ⟨hpc, hgt, hkV, hrd⟩ := Step.ldpStepR I hI invF words Site hCL hS4 hP hClean hDraws 2
    x2 (fun u => rdv 8 u (KitLdpPost.baseVal 0#5 u.regs + 40#64))
    (fun u => rdv 8 u (KitLdpPost.baseVal 0#5 u.regs + 40#64 + 8#64)) s t (by decide +kernel) enc_2
        rfl
    (by decide) (by decide) (by decide) (by decide) (fun u h => h) hR hcyc hInv.rdd hcfg
  have lo := hok.aLo
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ (by rw [hkV.1.1, hInv.sp]; rfl)
    hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q hq => ?_)
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset]) (fun h => absurd h (by decide))⟩
  · rw [hgt, hInv.gpr]
    have ha : KitLdpPost.baseVal 0#5 (seeReset s).regs = e.a := by
      rw [Step.baseVal_rd64 (by decide)]
      show s.regs.gpr[0] = _
      rw [hInv.gpr, e.g2_0]
    rw [ha]
    have h1 : rdv 8 (seeReset s) (e.a + 40#64) = e.l4 := by
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
      · exact hok.r4 j hj
      · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
    have h2 : rdv 8 (seeReset s) (e.a + 40#64 + 8#64) = e.l5 := by
      rw [show e.a + 40#64 + 8#64 = e.a + 48#64 by rw [BitVec.add_assoc]; rfl]
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
      · exact hok.r5 j hj
      · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
    rw [h1, h2]
    rfl
  · rw [hrd q hq.low, hInv.view q hq]
    rfl

/-- **Trace step 6** (`ldp`, limb slots at `X0 + 56`). -/
theorem hM6 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 6 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 7 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨c, acc, sF', B⟩ := start_of_ready I hI invF words Site 6 s hR
  have hav' := SvebM1b.formAvoidsOkPL_append_left hav_6
  have raw := raw_of B hav' hcyc
  obtain ⟨-, -, -, hcfg⟩ := Inv.hops B raw hcyc
  obtain ⟨hpc, hgt, hkV, hrd⟩ := Step.ldpStepR I hI invF words Site hCL hS4 hP hClean hDraws 6
    x6 (fun u => rdv 8 u (KitLdpPost.baseVal 0#5 u.regs + 56#64))
    (fun u => rdv 8 u (KitLdpPost.baseVal 0#5 u.regs + 56#64 + 8#64)) s t (by decide +kernel) enc_6
        rfl
    (by decide) (by decide) (by decide) (by decide) (fun u h => h) hR hcyc hInv.rdd hcfg
  have lo := hok.aLo
  refine ⟨hpc, Inv.next hok hInv B raw hcyc ?_ (by rw [hkV.1.1, hInv.sp]; rfl)
    hkV.2.2.2.2.1 hkV.2.2.2.2.2 (fun q hq => ?_)
    (fun q hq _ => by rw [hrd q hq, Step.el0ReadByte_seeReset]) (fun h => absurd h (by decide))⟩
  · rw [hgt, hInv.gpr]
    have ha : KitLdpPost.baseVal 0#5 (seeReset s).regs = e.a := by
      rw [Step.baseVal_rd64 (by decide)]
      show s.regs.gpr[0] = _
      rw [hInv.gpr, e.g6_0]
    rw [ha]
    have h1 : rdv 8 (seeReset s) (e.a + 56#64) = e.l6 := by
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
      · exact hok.r6 j hj
      · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
    have h2 : rdv 8 (seeReset s) (e.a + 56#64 + 8#64) = e.l7 := by
      rw [show e.a + 56#64 + 8#64 = e.a + 64#64 by rw [BitVec.add_assoc]; rfl]
      apply rdv_eq
      intro j hj
      rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
      · exact hok.r7 j hj
      · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
    rw [h1, h2]
    rfl
  · rw [hrd q hq.low, hInv.view q hq]
    rfl

end HM

end IsaWitness.Release.Function.IsCanonical.Main
