/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.SegB.RegCycle
public import IsaWitness.Release.Function.IsCanonical.Avoid5
public import IsaWitness.Release.Function.IsCanonical.Avoid6
public import IsaWitness.Release.Function.IsCanonical.SegB.Adrp
public import IsaWitness.Release.Function.IsCanonical.Orr
public import IsaWitness.Release.Export.KitL1Bits
public import IsaWitness.Release.Export.KitL1Prog
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical.SegB
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary.Alloc (raw_of)
set_option linter.unusedSectionVars false
set_option autoImplicit false


private theorem shl0 {w : Nat} (x : BitVec w) : x <<< (0 : Int) = x := by
  exact BitVec.shiftLeft_zero x

private theorem lsl0 : IsaWitness.Forms.Impl.Forms.AddSubShift.decShift 0#2 = .ShiftType_LSL := rfl

theorem x30_val (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z x30 g = 1#64 := by
  unfold KitL1.moveWideG
  simp [x30]
  have hz : ∀ old : BitVec 32, IsaWitness.Forms.Impl.Forms.MoveWide.moveResult
      ArmFull.MoveWideOp.MoveWideOp_Z 0#2 1#16 old =
      IsaWitness.Forms.Impl.Forms.MoveWide.moveResult
      ArmFull.MoveWideOp.MoveWideOp_Z 0#2 1#16 0#32 := fun _ => rfl
  rw [hz]
  decide

theorem x31_val (g : Vector (BitVec 64) 31) : orrV x31 g = g[0] := by
  simp [orrV, IsaWitness.Forms.Impl.Forms.LogicalShift.result, x31,
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, KitL1.rd64_G, KitL1.rd64G, KitL1.onGpr,
    IsaWitness.Forms.Impl.Forms.LogicalShift.value, IsaWitness.Forms.Impl.Forms.VariableShift.shift,
    IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    lsl0, shl0]

theorem x31_prog :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec .LogicalOp_ORR false false
        IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands).prog x31 =
      SvebM1b.regProg IsaWitness.Forms.Impl.Forms.LogicalShift.sites
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x31))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x31)) := rfl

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
    (hp : s.regs._PC = e.pcAt 1)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 1 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 2 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hp' : s.regs._PC = e.b + 0x1de4dc#64 := by
    rw [hp]
    change e.b + 0x1de470#64 + 108#64 = _
    rw [BitVec.add_assoc]; rfl
  have hout := adrpX10At I hI invF words Site hCL hS4 hP hClean hDraws 1
    (by decide +kernel) (fun u h => h) s t hR hcyc e.b hok.hb hp'
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 1 hInv hR hav_27 hcyc hout
    ?_ (fun _ => rfl)⟩
  rw [hInv.gpr]
  rfl

theorem hM4 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 4 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 5 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 4 _
      IsaWitness.Forms.Impl.Forms.MoveWide.Movz.data rfl
    (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.MoveWide.writeResult .MoveWideOp_Z x30)
    (IsaWitness.Forms.Impl.Forms.MoveWide.footprint x30) x30 enc_30
    (SvebM1b.btiCases_shape _ _ _ x30 _ _ _ (KitL1.moveWide_prog _ x30 (by decide +kernel)) real)
    (fun r => KitL1.moveWide_hW _ _ r) 8 (fun u => KitL1.moveWideG .MoveWideOp_Z x30 (KitL1.gprVec
        u))
    (KitL1.hWg_of_gpr _ 8 (fun g => KitL1.moveWideG .MoveWideOp_Z x30 g)
      (fun r => KitL1.moveWide_hWg _ _ r))
    KitL1.userNZCV
    (KitL1.hWf_keep (IsaWitness.Forms.Impl.Forms.MoveWide.writeResult .MoveWideOp_Z x30)
      (fun r => (KitL1.moveWide_kept _ _ r).1))
    (fun r => (KitL1.moveWide_kept _ _ r).2) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 4 hInv hR hav_30 hcyc hout
    ?_ (fun _ => rfl)⟩
  rw [x30_val, hInv.gpr]
  rfl

theorem hM5 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 5 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 6 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 5 _
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x31))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x31)) x31 enc_31
    (SvebM1b.btiCases_shape _ _ _ x31 _ _ _ x31_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 19 (fun u => orrV x31 (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 19 (fun g => orrV x31 g)
      (KitL1.logical_hWgA .LogicalOp_ORR false false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x31)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x31))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 5 hInv hR hav_31 hcyc hout
    ?_ (fun _ => rfl)⟩
  rw [KitL1.gprVec_projRegs, x31_val, hInv.gpr, e.g5_0]
  rfl


end HM

end IsaWitness.Release.Function.IsCanonical.SegB
