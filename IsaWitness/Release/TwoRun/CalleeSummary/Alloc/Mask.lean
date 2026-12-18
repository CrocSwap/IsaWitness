/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.RegCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.GAt
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Avoid1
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


def x9 : IsaWitness.Forms.Impl.Forms.MaskImmediate.Fields := ⟨1#1, 1#1, 61#6, 29#6, 9#5, 9#5⟩
theorem enc_9 : IsaWitness.Forms.Impl.Forms.LogicalImm.And.data.encode x9 = word 9 := by
  decide +kernel

theorem mask_prog :
    (IsaWitness.Forms.Impl.Forms.LogicalImm.execSpec .LogicalOp_AND false).prog x9 =
      regProg [3943]
        (IsaWitness.Forms.Impl.Forms.LogicalImm.resultRegs .LogicalOp_AND false
          9#5 9#5 0x1fffffff8#64)
        (IsaWitness.Forms.Impl.Forms.LogicalImm.resultFootprint false 9#5) := by
  rw [KitL1.logicalImm_prog _ _ _ (by decide +kernel) (by decide +kernel)]
  have hm : ((IsaWitness.Forms.Impl.Forms.LogicalImm.masks x9).get
      (by decide +kernel)).1 = 0x1fffffff8#64 := by
    apply BitVec.eq_of_toNat_eq
    decide +kernel
  rw [hm]
  rfl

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

theorem hM9 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 9 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 10 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 9 _
    IsaWitness.Forms.Impl.Forms.LogicalImm.And.data rfl (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalImm.resultRegs .LogicalOp_AND false 9#5 9#5 0x1fffffff8#64)
    (IsaWitness.Forms.Impl.Forms.LogicalImm.resultFootprint false 9#5) x9 enc_9
    (guardedCases_shape _ _ _ _ x9 (by decide +kernel) _ _ _ mask_prog real)
    (KitL1.logicalImm_hW _ _ _ _ _) 9
    (fun u => Sail.BitVec.zeroExtend
      (KitL1.logicalImmG .LogicalOp_AND 9#5 0x1fffffff8#64 (KitL1.gprVec u)) 64)
    (KitL1.hWg_of_gpr _ 9 (fun g => Sail.BitVec.zeroExtend
      (KitL1.logicalImmG .LogicalOp_AND 9#5 0x1fffffff8#64 g) 64)
      (KitL1.logicalImm_hWg _ _ _ _ _))
    KitL1.userNZCV (KitL1.hWf_keep _ (fun _ => rfl))
    (KitL1.logicalImm_kept _ _ _ _ _ (Or.inl (by decide))) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 9 hInv hR hav_9 hcyc hout
    ?_ rfl (fun _ => rfl)⟩
  rw [KitL1.gprVec_projRegs, IsaWitness.ModelIface.SailEq.zeroExtend_eq]
  show s.regs.gpr.setIfInBounds 9 (s.regs.gpr[9] &&& 0x1fffffff8#64) = _
  rw [hInv.gpr, e.g9_9]
  rfl

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
