/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.RegCycle
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.GAt
public import IsaWitness.Release.Export.KitL1Bits
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Avoid0
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Avoid1
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Avoid2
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



private theorem shl0 {w : Nat} (x : BitVec w) : x <<< (0 : Int) = x := by
  show BitVec.shiftLeft x 0 = x
  exact BitVec.shiftLeft_zero x

private theorem lo32 (x : BitVec 64) : BitVec.extractLsb 31 0 x = BitVec.setWidth 32 x := by
  ext i hi; simp [BitVec.extractLsb]

private theorem lsl0 : IsaWitness.Forms.Impl.Forms.AddSubShift.decShift 0#2 = .ShiftType_LSL := rfl

def x4 : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields := ⟨0#1, 0#2, 0#5, 0#6, 31#5, 1#5⟩
theorem enc_4 : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data.encode x4 = word 4 := by
  decide +kernel

theorem x4_prog :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec .LogicalOp_ORR false false
        IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands).prog x4 =
      SvebM1b.regProg IsaWitness.Forms.Impl.Forms.LogicalShift.sites
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4)) := rfl

theorem x4_val (g : Vector (BitVec 64) 31) :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4) (KitL1.onGpr g)).1 =
      (g[0].setWidth 32).setWidth 64 := by
  simp [IsaWitness.Forms.Impl.Forms.LogicalShift.result, x4,
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, KitL1.rd32_G, KitL1.rd32G, KitL1.onGpr,
    IsaWitness.Forms.Impl.Forms.LogicalShift.value, IsaWitness.Forms.Impl.Forms.VariableShift.shift,
    IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    IsaWitness.ModelIface.SailEq.zeroExtend_eq, lsl0, shl0, lo32]


def x5 : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields := ⟨0#1, 0#2, 0#5, 0#6, 31#5, 19#5⟩
theorem enc_5 : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data.encode x5 = word 5 := by
  decide +kernel

theorem x5_prog :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec .LogicalOp_ORR false false
        IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands).prog x5 =
      SvebM1b.regProg IsaWitness.Forms.Impl.Forms.LogicalShift.sites
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5)) := rfl

theorem x5_val (g : Vector (BitVec 64) 31) :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5) (KitL1.onGpr g)).1 =
      (g[0].setWidth 32).setWidth 64 := by
  simp [IsaWitness.Forms.Impl.Forms.LogicalShift.result, x5,
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, KitL1.rd32_G, KitL1.rd32G, KitL1.onGpr,
    IsaWitness.Forms.Impl.Forms.LogicalShift.value, IsaWitness.Forms.Impl.Forms.VariableShift.shift,
    IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    IsaWitness.ModelIface.SailEq.zeroExtend_eq, lsl0, shl0, lo32]


def x11 : IsaWitness.Forms.Impl.Forms.AddSubShift.Fields := ⟨1#1, 0#2, 9#5, 0#6, 8#5, 9#5⟩
theorem enc_11 : IsaWitness.Forms.Impl.Forms.AddSubShift.Add.data.encode x11 = word 11 := by
  decide +kernel

theorem x11_prog :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.execSpec false false).prog x11 =
      SvebM1b.regProg [3918, 3919, 3920]
          (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false false x11)
        (IsaWitness.Forms.Impl.Forms.AddSubShift.resultFootprint false x11) := rfl
theorem x11_val (g : Vector (BitVec 64) 31) :
    (IsaWitness.Forms.Impl.Forms.AddSubShift.result false false x11 (KitL1.onGpr g)).1 = g[8]
        + g[9] := by
  simp [IsaWitness.Forms.Impl.Forms.AddSubShift.result, x11, KitL1.awc_add64, KitL1.rd64_G,
      KitL1.rd64G, KitL1.onGpr,
    IsaWitness.Forms.Impl.Forms.AddSubShift.decShift,
        IsaWitness.Forms.Impl.Forms.AddSubShift.shiftV]
  exact shl0 _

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

theorem hM4 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 4 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 5 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 4 _
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl
    (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4)) x4
            enc_4
    (SvebM1b.btiCases_shape _ _ _ x4 _ _ _ x4_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 1
    (fun u => (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4)
      (KitL1.onGpr (KitL1.gprVec u))).1)
    (KitL1.hWg_of_gpr _ 1 (fun g =>
        (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4) (KitL1.onGpr g)).1)
      (KitL1.logical_hWgA .LogicalOp_ORR false false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 4 hInv hR hav_4 hcyc hout
    ?_ rfl (fun _ => rfl)⟩
  rw [KitL1.gprVec_projRegs, x4_val, hInv.gpr, e.g4_0]
  rfl

theorem hM5 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 5 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 6 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 5 _
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl
    (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5)) x5
            enc_5
    (SvebM1b.btiCases_shape _ _ _ x5 _ _ _ x5_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 19
    (fun u => (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5)
      (KitL1.onGpr (KitL1.gprVec u))).1)
    (KitL1.hWg_of_gpr _ 19 (fun g =>
        (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5) (KitL1.onGpr g)).1)
      (KitL1.logical_hWgA .LogicalOp_ORR false false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 5 hInv hR hav_5 hcyc hout
    ?_ rfl (fun _ => rfl)⟩
  rw [KitL1.gprVec_projRegs, x5_val, hInv.gpr, e.g5_0]
  rfl

theorem hM11 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 11 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 12 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 11 _
      IsaWitness.Forms.Impl.Forms.AddSubShift.Add.data rfl
    (by decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubShift.writeResult false false x11)
    (IsaWitness.Forms.Impl.Forms.AddSubShift.resultFootprint false x11) x11
        enc_11
    (SvebM1b.btiCases_shape _ _ _ x11 _ _ _ x11_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 9
    (fun u => (IsaWitness.Forms.Impl.Forms.AddSubShift.result false false x11 (KitL1.onGpr
        (KitL1.gprVec u))).1)
    (KitL1.hWg_of_gpr _ 9 (fun g =>
        (IsaWitness.Forms.Impl.Forms.AddSubShift.result false false x11 (KitL1.onGpr g)).1)
      (KitL1.addSub_hWgA false false x11))
    KitL1.userNZCV (KitL1.addSub_hWf_keep false x11) (fun r => KitL1.flagWrite_kept _ _ _ _ r)
    (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 11 hInv hR hav_11 hcyc hout
    ?_ rfl (fun _ => rfl)⟩
  rw [KitL1.gprVec_projRegs, x11_val, hInv.gpr, e.g11_8, e.g11_9]
  rfl

end HM

end IsaWitness.Release.TwoRun.CalleeSummary.Alloc
