/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.MemCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.GAt
public import IsaWitness.Release.TwoRun.CalleeSummary.Push.Cases
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Half
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Avoid0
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

theorem hM1 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 1 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 2 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ks, hc⟩ := Push.cases_str
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  refine hM_st I hI hCL hS4 hP hClean hDraws e hok s0 s t 1 hInv hR hav_1 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc x1
    enc_1 64 31#5 19#5 16#64 prog_1 (fun u h => h) (e.sp - 16#64)
    (Push.Ent.le e.g0[19]) ?_ (by rw [db]; simp [Ent.stores]) (by rw [db]; decide)
    ?_ rfl rfl (fun q => by rw [db]; rfl)
  · show s.regs.SP_EL0 + 16#64 = _
    rw [hInv.sp]
    show e.sp - 32#64 + 16#64 = _
    bv_omega
  · intro j hj
    have hv := e.g1_19
    rw [← hInv.gpr] at hv
    simp [IsaWitness.Forms.Impl.LdstKit.storeData]
    rw [hv]
    rfl

theorem hM14 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 14 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 15 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ks, hc⟩ := Push.cases_str
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  refine hM_st I hI hCL hS4 hP hClean hDraws e hok s0 s t 14 hInv hR hav_14 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc x14
    enc_14 64 10#5 11#5 0#64 prog_14 (fun u h => h) (e.tls + 32#64)
    (Push.Ent.le (e.counter + 1#64)) ?_ (by rw [db]; simp [Ent.stores]) (by rw [db]; decide)
    ?_ rfl rfl (fun q => by rw [db]; rfl)
  · rw [KitStore.storeVAB, Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[10] + 0#64 = _
    rw [hInv.gpr, e.g14_10, BitVec.add_zero]
  · intro j hj
    have hv := e.g14_11
    rw [← hInv.gpr] at hv
    simp [IsaWitness.Forms.Impl.LdstKit.storeData]
    rw [hv]
    rfl

theorem hM19 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 19 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 20 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ks, hc⟩ := Push.cases_str
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  refine hM_st I hI hCL hS4 hP hClean hDraws e hok s0 s t 19 hInv hR hav_19 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc x19
    enc_19 64 0#5 31#5 0#64 prog_19 (fun u h => h) (e.base)
    (Push.Ent.le 0#64) ?_ (by rw [db]; simp [Ent.stores]) (by rw [db]; decide)
    ?_ rfl rfl (fun q => by rw [db]; rfl)
  · rw [KitStore.storeVAB, Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[0] + 0#64 = _
    rw [hInv.gpr, e.g19_0, BitVec.add_zero]
  · intro j hj
    simp [IsaWitness.Forms.Impl.LdstKit.storeData]
    rw [db] at hj
    obtain h | h | h | h | h | h | h | h :
        j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    all_goals subst j; rfl

theorem hM20 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 20 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 21 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ks, hc⟩ := Push.cases_str
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 64 = 8 := by decide
  refine hM_st I hI hCL hS4 hP hClean hDraws e hok s0 s t 20 hInv hR hav_20 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc x20
    enc_20 64 9#5 8#5 8#64 prog_20 (fun u h => h) (e.pg + 8#64)
    (Push.Ent.le e.next) ?_ (by rw [db]; simp [Ent.stores]) (by rw [db]; decide)
    ?_ rfl rfl (fun q => by rw [db]; rfl)
  · rw [KitStore.storeVAB, Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[9] + 8#64 = _
    rw [hInv.gpr, e.g20_9]
  · intro j hj
    have hv := e.g20_8
    rw [← hInv.gpr] at hv
    simp [IsaWitness.Forms.Impl.LdstKit.storeData]
    rw [hv]
    rfl

theorem hM22 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 22 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 23 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ks, hc⟩ := Push.cases_str
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 32 = 4 := by decide
  refine hM_st I hI hCL hS4 hP hClean hDraws e hok s0 s t 22 hInv hR hav_22 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.StrImmU.data rfl (by decide +kernel) _ _ ks hc x22
    enc_22 32 9#5 8#5 16#64 prog_22 (fun u h => h) (e.pg + 16#64)
    (Push.Ent.le (e.used + 1#32)) ?_ (by rw [db]; simp [Ent.stores]) (by rw [db]; decide)
    ?_ rfl rfl (fun q => by rw [db]; rfl)
  · rw [KitStore.storeVAB, Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[9] + 16#64 = _
    rw [hInv.gpr, e.g22_9]
  · intro j hj
    have hv := e.g22_8
    rw [← hInv.gpr] at hv
    simp [IsaWitness.Forms.Impl.LdstKit.storeData]
    rw [hv]
    unfold Push.Ent.le
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [KitLoad.castWidth_toNat (by decide)]
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h64 : i < 64 := by omega
    simp [BitVec.extractLsb, hi, h64]

theorem hM23 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 23 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 24 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  obtain ⟨ks, hc⟩ := cases_strh
  have db : IsaWitness.Forms.Impl.LdstKit.dbytes 16 = 2 := by decide
  refine hM_st I hI hCL hS4 hP hClean hDraws e hok s0 s t 23 hInv hR hav_23 hcyc
    IsaWitness.Forms.Impl.Forms.LoadStore.StrhImmU.data rfl (by decide +kernel) _ _ ks hc x23
    enc_23 16 0#5 19#5 4#64 prog_23 (fun u h => h) (e.base + 4#64)
    (Push.Ent.le (e.size.setWidth 16)) ?_ (by rw [db]; simp [Ent.stores]) (by rw [db]; decide)
    ?_ rfl rfl (fun q => by rw [db]; rfl)
  · rw [KitStore.storeVAB, Step.baseVal_rd64 (by decide)]
    show s.regs.gpr[0] + 4#64 = _
    rw [hInv.gpr, e.g23_0]
  · intro j hj
    have hv := e.g23_19
    rw [← hInv.gpr] at hv
    simp [IsaWitness.Forms.Impl.LdstKit.storeData]
    rw [hv]
    unfold Push.Ent.le
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [KitLoad.castWidth_toNat (by decide)]
    apply congrArg BitVec.toNat
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h32 : i < 32 := by omega
    have h64 : i < 64 := by omega
    simp [BitVec.extractLsb, Ent.size, hi, h32, h64]

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
