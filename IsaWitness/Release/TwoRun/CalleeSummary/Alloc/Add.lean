/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.RegCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.GAt
public import IsaWitness.Release.Export.KitL1Bits
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Avoid1
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Avoid2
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



def x6 : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields := ⟨1#1, 8#5, 8#5, 0#12, 1#1⟩
theorem enc_6 : IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data.encode x6 = word 6 := by
  decide +kernel

theorem x6_val (u : UserRegs) : (KitL1.addSubImmU false x6 u).1 = u.gpr 8 + 0#64 := by
  simp [KitL1.addSubImmU, KitL1.op64U, x6, KitL1.awc_add64,
      IsaWitness.Forms.Impl.Forms.AddSubImm.immOf,
    IsaWitness.ModelIface.SailEq.zeroExtend_eq]


def x7 : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields := ⟨1#1, 9#5, 1#5, 7#12, 0#1⟩
theorem enc_7 : IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data.encode x7 = word 7 := by
  decide +kernel

theorem x7_val (u : UserRegs) : (KitL1.addSubImmU false x7 u).1 = u.gpr 1 + 7#64 := by
  simp [KitL1.addSubImmU, KitL1.op64U, x7, KitL1.awc_add64,
      IsaWitness.Forms.Impl.Forms.AddSubImm.immOf,
    IsaWitness.ModelIface.SailEq.zeroExtend_eq]


def x8 : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields := ⟨1#1, 10#5, 8#5, 32#12, 0#1⟩
theorem enc_8 : IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data.encode x8 = word 8 := by
  decide +kernel

theorem x8_val (u : UserRegs) : (KitL1.addSubImmU false x8 u).1 = u.gpr 8 + 32#64 := by
  simp [KitL1.addSubImmU, KitL1.op64U, x8, KitL1.awc_add64,
      IsaWitness.Forms.Impl.Forms.AddSubImm.immOf,
    IsaWitness.ModelIface.SailEq.zeroExtend_eq]


def x12 : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields := ⟨1#1, 11#5, 11#5, 1#12, 0#1⟩
theorem enc_12 : IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data.encode x12 = word 12 := by
  decide +kernel

theorem x12_val (u : UserRegs) : (KitL1.addSubImmU false x12 u).1 = u.gpr 11 + 1#64 := by
  simp [KitL1.addSubImmU, KitL1.op64U, x12, KitL1.awc_add64,
      IsaWitness.Forms.Impl.Forms.AddSubImm.immOf,
    IsaWitness.ModelIface.SailEq.zeroExtend_eq]


def x21 : IsaWitness.Forms.Impl.Forms.AddSubImm.Fields := ⟨0#1, 8#5, 10#5, 1#12, 0#1⟩
theorem enc_21 : IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data.encode x21 = word 21 := by
  decide +kernel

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

theorem hM6 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 6 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 7 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 6 _
      IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl
    (by decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false x6)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false x6) x6
        enc_6
    (SvebM1b.btiCases_shape _ _ _ x6 _ _ _ (CardW11.addImm_prog x6) real)
    (KitL1.addSubImm_hW false false x6) 8 (fun u => (KitL1.addSubImmU false x6 u).1)
    (KitL1.addSubImm_hWg false false x6) KitL1.userNZCV (KitL1.addSubImm_hWf_keep false x6)
    (KitL1.addSubImm_hK false false x6 (Or.inl (by decide))) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 6 hInv hR hav_6 hcyc hout
    ?_ rfl (fun _ => rfl)⟩
  rw [x6_val]
  show s.regs.gpr.setIfInBounds 8 (s.regs.gpr[8] + 0#64) = _
  rw [hInv.gpr, e.g6_8, BitVec.add_zero]
  rfl

theorem hM7 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 7 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 8 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 7 _
      IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl
    (by decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false x7)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false x7) x7
        enc_7
    (SvebM1b.btiCases_shape _ _ _ x7 _ _ _ (CardW11.addImm_prog x7) real)
    (KitL1.addSubImm_hW false false x7) 9 (fun u => (KitL1.addSubImmU false x7 u).1)
    (KitL1.addSubImm_hWg false false x7) KitL1.userNZCV (KitL1.addSubImm_hWf_keep false x7)
    (KitL1.addSubImm_hK false false x7 (Or.inl (by decide))) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 7 hInv hR hav_7 hcyc hout
    ?_ rfl (fun _ => rfl)⟩
  rw [x7_val]
  show s.regs.gpr.setIfInBounds 9 (s.regs.gpr[1] + 7#64) = _
  rw [hInv.gpr, e.g7_1]
  rfl

theorem hM8 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 8 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 9 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 8 _
      IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl
    (by decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false x8)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false x8) x8
        enc_8
    (SvebM1b.btiCases_shape _ _ _ x8 _ _ _ (CardW11.addImm_prog x8) real)
    (KitL1.addSubImm_hW false false x8) 10 (fun u => (KitL1.addSubImmU false x8 u).1)
    (KitL1.addSubImm_hWg false false x8) KitL1.userNZCV (KitL1.addSubImm_hWf_keep false x8)
    (KitL1.addSubImm_hK false false x8 (Or.inl (by decide))) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 8 hInv hR hav_8 hcyc hout
    ?_ rfl (fun _ => rfl)⟩
  rw [x8_val]
  show s.regs.gpr.setIfInBounds 10 (s.regs.gpr[8] + 32#64) = _
  rw [hInv.gpr, e.g8_8]
  rfl

theorem hM12 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 12 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 13 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 12 _
      IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl
    (by decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false x12)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false x12) x12
        enc_12
    (SvebM1b.btiCases_shape _ _ _ x12 _ _ _ (CardW11.addImm_prog x12) real)
    (KitL1.addSubImm_hW false false x12) 11 (fun u => (KitL1.addSubImmU false x12 u).1)
    (KitL1.addSubImm_hWg false false x12) KitL1.userNZCV (KitL1.addSubImm_hWf_keep false x12)
    (KitL1.addSubImm_hK false false x12 (Or.inl (by decide))) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 12 hInv hR hav_12 hcyc hout
    ?_ rfl (fun _ => rfl)⟩
  rw [x12_val]
  show s.regs.gpr.setIfInBounds 11 (s.regs.gpr[11] + 1#64) = _
  rw [hInv.gpr, e.g12_11]
  rfl

theorem hM21 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 21 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 22 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 21 _
      IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl
    (by decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false x21)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false x21) x21
        enc_21
    (SvebM1b.btiCases_shape _ _ _ x21 _ _ _ (CardW11.addImm_prog x21) real)
    (KitL1.addSubImm_hW false false x21) 8 (fun u => (KitL1.addSubImmU false x21 u).1)
    (KitL1.addSubImm_hWg false false x21) KitL1.userNZCV (KitL1.addSubImm_hWf_keep false x21)
    (KitL1.addSubImm_hK false false x21 (Or.inl (by decide))) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 21 hInv hR hav_21 hcyc hout
    ?_ rfl (fun _ => rfl)⟩
  rw [KitL1.addSubImmU_val32 _ _ _ (by decide), IsaWitness.ModelIface.SailEq.zeroExtend_eq]
  show s.regs.gpr.setIfInBounds 8 ((s.regs.gpr[10].setWidth 32 + 1#32).setWidth 64) = _
  rw [hInv.gpr, e.g21_10]
  have h : (e.used.setWidth 64).setWidth 32 = e.used := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  rw [h]
  rfl

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
