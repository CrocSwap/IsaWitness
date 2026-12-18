/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.MemCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.GAt
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Cases
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Avoid2
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Avoid3
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Avoid4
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
      some W → ∀ (cs : Case W.spec.Fields), cs ∈ W.spec.cases → ∀ x, (cs.prog real x).DrawsSafe)
include hCL hS4 hP hClean hDraws

open Push (ldVal rdv_eq)

theorem hM13 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 13 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 14 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have ha : KitLdpPost.baseVal 9#5 (seeReset s).regs + 280#64 = e.slot := by
    rw [Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[9] + 280#64 = _
    rw [hInv.gpr, e.g13_9]
  have hv : ldVal 8 9#5 280#64 (seeReset s) = e.pg := by
    unfold ldVal
    rw [ha, BitVec.setWidth_eq]
    apply rdv_eq
    intro j hj
    rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.page j hj
    · have := hok.slotLo
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 13 hInv hR hav_13 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc x13
    enc_13 64 64 false 9#5 9#5 280#64 prog_13 (by decide) (ldVal 8 9#5 280#64)
    (fun u h => h.1) (fun u h => h.2) (by rw [hv]; rfl) rfl (fun _ => rfl)

theorem hM15 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 15 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 16 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have ha : KitLdpPost.baseVal 9#5 (seeReset s).regs + 8#64 = e.pg + 8#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[9] + 8#64 = _
    rw [hInv.gpr, e.g15_9]
  have hv : ldVal 8 9#5 8#64 (seeReset s) = e.base := by
    unfold ldVal
    rw [ha, BitVec.setWidth_eq]
    apply rdv_eq
    intro j hj
    rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.head j hj
    · have := hok.pgLo
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 15 hInv hR hav_15 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc x15
    enc_15 64 64 false 9#5 0#5 8#64 prog_15 (by decide) (ldVal 8 9#5 8#64)
    (fun u h => h.1) (fun u h => h.2) (by rw [hv]; rfl) rfl (fun _ => rfl)

theorem hM17 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 17 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 18 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have ha : KitLdpPost.baseVal 0#5 (seeReset s).regs + 0#64 = e.base := by
    rw [Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[0] + 0#64 = _
    rw [hInv.gpr, e.g17_0, BitVec.add_zero]
  have hv : ldVal 8 0#5 0#64 (seeReset s) = e.next := by
    unfold ldVal
    rw [ha, BitVec.setWidth_eq]
    apply rdv_eq
    intro j hj
    rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.link j hj
    · have := hok.baseLo
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 17 hInv hR hav_17 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc x17
    enc_17 64 64 false 0#5 8#5 0#64 prog_17 (by decide) (ldVal 8 0#5 0#64)
    (fun u h => h.1) (fun u h => h.2) (by rw [hv]; rfl) rfl (fun _ => rfl)

theorem hM18 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 18 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 19 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have ha : KitLdpPost.baseVal 9#5 (seeReset s).regs + 16#64 = e.pg + 16#64 := by
    rw [Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[9] + 16#64 = _
    rw [hInv.gpr, e.g18_9]
  have hv : ldVal 4 9#5 16#64 (seeReset s) = e.used.setWidth 64 := by
    unfold ldVal
    rw [ha]
    congr 1; apply rdv_eq
    intro j hj
    rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.count j hj
    · have := hok.pgLo
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 18 hInv hR hav_18 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc x18
    enc_18 32 32 false 9#5 10#5 16#64 prog_18 (by decide) (ldVal 4 9#5 16#64)
    (fun u h => h.1) (fun u h => h.2) (by rw [hv]; rfl) rfl (fun _ => rfl)

theorem hM24 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 24 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 25 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have ha : KitLdpPost.baseVal 31#5 (seeReset s).regs + 16#64 = e.sp - 16#64 := by
    show s.regs.SP_EL0 + 16#64 = _
    rw [hInv.sp]
    show e.sp - 32#64 + 16#64 = _
    bv_omega
  have hv : ldVal 8 31#5 16#64 (seeReset s) = e.g0[19] := by
    unfold ldVal
    rw [ha, BitVec.setWidth_eq]
    apply rdv_eq
    intro j hj
    rw [hInv.view _ (KitMem.Untagged.of_lt ?_)]
    · exact hok.saved j hj
    · have := hok.spLo
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
  obtain ⟨ks, hc⟩ := Push.cases_ldr
  exact hM_ld I hI hCL hS4 hP hClean hDraws e hok s0 s t 24 hInv hR hav_24 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.LdrImmU.data rfl (by decide +kernel) _ _ ks hc x24
    enc_24 64 64 false 31#5 19#5 16#64 prog_24 (by decide) (ldVal 8 31#5 16#64)
    (fun u h => h.1) (fun u h => h.2) (by rw [hv]; rfl) rfl (fun _ => rfl)

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
