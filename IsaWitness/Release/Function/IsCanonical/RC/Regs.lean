/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.RC.RegCycle
public import IsaWitness.Release.Function.IsCanonical.Avoid7
public import IsaWitness.Release.Function.IsCanonical.Avoid8
public import IsaWitness.Release.TwoRun.CalleeSummary.DecRef.Flags
public import IsaWitness.Release.Function.IsCanonical.Orr
public import IsaWitness.Release.Export.KitL1Bits
public import IsaWitness.Release.Export.KitL1Prog
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical.RC
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false


private theorem shl0 {w : Nat} (x : BitVec w) : x <<< (0 : Int) = x := by
  exact BitVec.shiftLeft_zero x

private theorem lsl0 : IsaWitness.Forms.Impl.Forms.AddSubShift.decShift 0#2 = .ShiftType_LSL := rfl

theorem x37_val (g : Vector (BitVec 64) 31) : orrV x37 g = g[0] := by
  simp [orrV, IsaWitness.Forms.Impl.Forms.LogicalShift.result, x37,
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, KitL1.rd64_G, KitL1.rd64G, KitL1.onGpr,
    IsaWitness.Forms.Impl.Forms.LogicalShift.value, IsaWitness.Forms.Impl.Forms.VariableShift.shift,
    IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    lsl0, shl0]

theorem x37_prog :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec .LogicalOp_ORR false false
        IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands).prog x37 =
      SvebM1b.regProg IsaWitness.Forms.Impl.Forms.LogicalShift.sites
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x37))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x37)) := rfl

theorem x40_val (g : Vector (BitVec 64) 31) : orrV x40 g = g[19] := by
  simp [orrV, IsaWitness.Forms.Impl.Forms.LogicalShift.result, x40,
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, KitL1.rd64_G, KitL1.rd64G, KitL1.onGpr,
    IsaWitness.Forms.Impl.Forms.LogicalShift.value, IsaWitness.Forms.Impl.Forms.VariableShift.shift,
    IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    lsl0, shl0]

theorem x40_prog :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec .LogicalOp_ORR false false
        IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands).prog x40 =
      SvebM1b.regProg IsaWitness.Forms.Impl.Forms.LogicalShift.sites
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x40))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x40)) := rfl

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

theorem hM1 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 1 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 2 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 1 _
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x37))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x37)) x37 enc_37
    (SvebM1b.btiCases_shape _ _ _ x37 _ _ _ x37_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 20 (fun u => orrV x37 (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 20 (fun g => orrV x37 g)
      (KitL1.logical_hWgA .LogicalOp_ORR false false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x37)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x37))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 1 hInv hR hav_37 hcyc hout
    ?_ (fun h => absurd h (by decide))⟩
  rw [KitL1.gprVec_projRegs, x37_val, hInv.gpr]
  simp [Ent.gAt, Ent.stepG]


theorem hM4 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 4 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 5 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 4 _
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x40))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x40)) x40 enc_40
    (SvebM1b.btiCases_shape _ _ _ x40 _ _ _ x40_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 0 (fun u => orrV x40 (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 0 (fun g => orrV x40 g)
      (KitL1.logical_hWgA .LogicalOp_ORR false false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x40)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x40))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 4 hInv hR hav_40 hcyc hout
    ?_ (fun h => absurd h (by decide))⟩
  rw [KitL1.gprVec_projRegs, x40_val, hInv.gpr]
  simp [Ent.gAt, Ent.stepG, Ent.blk]


open Push (subsImm_prog)
theorem hM2 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 2 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 3 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 2 _
      IsaWitness.Forms.Impl.Forms.AddSubImm.Subs.data rfl
    (by decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult true true x38)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint true x38) x38
        enc_38
    (SvebM1b.btiCases_shape
      _ _ _ x38 _ _ _ (subsImm_prog x38) real)
    (KitL1.addSubImm_hW true true x38) 9 (fun u => (KitL1.addSubImmU true x38 u).1)
    (KitL1.addSubImm_hWg true true x38) (fun u => (KitL1.addSubImmU true x38 u).2)
    (KitL1.addSubImm_hWf true x38) (KitL1.addSubImm_hK true true x38 (by decide))
    (fun u h => h) s t hR hcyc
  have h8 : (projRegs s).gpr 8 = 1#64 := by
    show s.regs.gpr[8] = _
    rw [hInv.gpr]
    simp [Ent.gAt, Ent.stepG]
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 2 hInv hR hav_38 hcyc hout
    ?_ (fun _ => ?_)⟩
  · have hv : (KitL1.addSubImmU true x38 (projRegs s)).1 =
        (((projRegs s).gpr 8).setWidth 32 - 1#32).setWidth 64 := by
      rw [KitL1.addSubImmU_val32 _ _ _ (by decide), IsaWitness.ModelIface.SailEq.zeroExtend_eq]
      rfl
    rw [hv, h8, hInv.gpr]
    rfl
  · obtain ⟨-, -, ⟨-, hZ, -, -⟩, -⟩ := hout
    apply DecRef.ne_false_of_flags
    have hf : (KitL1.addSubImmU true x38 (projRegs s)).2 =
        (AddWithCarry (((projRegs s).gpr 8).setWidth 32)
          (IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2 true
            (IsaWitness.Forms.Impl.Forms.AddSubImm.immOf32 1#12 0#1))
          (IsaWitness.Forms.Impl.Forms.AddSubImm.cin true)).2 := rfl
    rw [hZ, hf, h8]
    decide +kernel

end HM
end IsaWitness.Release.Function.IsCanonical.RC
