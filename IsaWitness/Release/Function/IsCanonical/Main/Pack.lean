/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.Main.RegCycle
public import IsaWitness.Release.Function.IsCanonical.Orr
public import IsaWitness.Release.Function.IsCanonical.Avoid3
public import IsaWitness.Release.Function.IsCanonical.Avoid4
public import IsaWitness.Release.Export.KitL1Bits
public import IsaWitness.Release.Export.KitL1Prog
public import IsaWitness.Release.TwoRun.CalleeSummary.Alloc.Add
/-!
# `Release.Function.IsCanonical.Main.Pack`: segment A's frame pointer, size and packing

Step 17 (`mov x29, sp`), step 18 (`mov w0, #40`, the allocation size) and steps 19-22
(`orr xD, xLo, xHi, lsl #32`: the four packed limbs `p0`, …, `p3` in `x20`, …, `x23`).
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
set_option linter.unusedSectionVars false
set_option autoImplicit false



private theorem shl32 {w : Nat} (x : BitVec w) : x <<< (32 : Int) = x <<< 32 := rfl

private theorem lsl0 : IsaWitness.Forms.Impl.Forms.AddSubShift.decShift 0#2 = .ShiftType_LSL := rfl

theorem x19_val (u : UserRegs) : (KitL1.addSubImmU false x19 u).1 = u.sp + 0#64 := by
  simp [KitL1.addSubImmU, KitL1.op64U, x19, KitL1.awc_add64,
      IsaWitness.Forms.Impl.Forms.AddSubImm.immOf,
    IsaWitness.ModelIface.SailEq.zeroExtend_eq]

theorem x20_val (g : Vector (BitVec 64) 31) : KitL1.moveWideG .MoveWideOp_Z x20 g = 40#64 := by
  unfold KitL1.moveWideG
  simp [x20]
  have hz : ∀ old : BitVec 32, IsaWitness.Forms.Impl.Forms.MoveWide.moveResult
      ArmFull.MoveWideOp.MoveWideOp_Z 0#2 40#16 old =
      IsaWitness.Forms.Impl.Forms.MoveWide.moveResult
      ArmFull.MoveWideOp.MoveWideOp_Z 0#2 40#16 0#32 := fun _ => rfl
  rw [hz]
  decide

theorem x21_val (g : Vector (BitVec 64) 31) : orrV x21 g = g[8] ||| g[9] <<< 32 := by
  simp [orrV, IsaWitness.Forms.Impl.Forms.LogicalShift.result, x21,
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, KitL1.rd64_G, KitL1.rd64G, KitL1.onGpr,
    IsaWitness.Forms.Impl.Forms.LogicalShift.value, IsaWitness.Forms.Impl.Forms.VariableShift.shift,
    IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    lsl0, shl32]

theorem x21_prog :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec .LogicalOp_ORR false false
        IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands).prog x21 =
      SvebM1b.regProg IsaWitness.Forms.Impl.Forms.LogicalShift.sites
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x21))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x21)) := rfl

theorem x22_val (g : Vector (BitVec 64) 31) : orrV x22 g = g[10] ||| g[11] <<< 32 := by
  simp [orrV, IsaWitness.Forms.Impl.Forms.LogicalShift.result, x22,
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, KitL1.rd64_G, KitL1.rd64G, KitL1.onGpr,
    IsaWitness.Forms.Impl.Forms.LogicalShift.value, IsaWitness.Forms.Impl.Forms.VariableShift.shift,
    IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    lsl0, shl32]

theorem x22_prog :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec .LogicalOp_ORR false false
        IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands).prog x22 =
      SvebM1b.regProg IsaWitness.Forms.Impl.Forms.LogicalShift.sites
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x22))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x22)) := rfl

theorem x23_val (g : Vector (BitVec 64) 31) : orrV x23 g = g[12] ||| g[13] <<< 32 := by
  simp [orrV, IsaWitness.Forms.Impl.Forms.LogicalShift.result, x23,
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, KitL1.rd64_G, KitL1.rd64G, KitL1.onGpr,
    IsaWitness.Forms.Impl.Forms.LogicalShift.value, IsaWitness.Forms.Impl.Forms.VariableShift.shift,
    IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    lsl0, shl32]

theorem x23_prog :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec .LogicalOp_ORR false false
        IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands).prog x23 =
      SvebM1b.regProg IsaWitness.Forms.Impl.Forms.LogicalShift.sites
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x23))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x23)) := rfl

theorem x24_val (g : Vector (BitVec 64) 31) : orrV x24 g = g[14] ||| g[15] <<< 32 := by
  simp [orrV, IsaWitness.Forms.Impl.Forms.LogicalShift.result, x24,
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, KitL1.rd64_G, KitL1.rd64G, KitL1.onGpr,
    IsaWitness.Forms.Impl.Forms.LogicalShift.value, IsaWitness.Forms.Impl.Forms.VariableShift.shift,
    IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    lsl0, shl32]

theorem x24_prog :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec .LogicalOp_ORR false false
        IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands).prog x24 =
      SvebM1b.regProg IsaWitness.Forms.Impl.Forms.LogicalShift.sites
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x24))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x24)) := rfl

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

/-- **Trace step 17** (`mov x29, sp`, word 19). -/
theorem hM17 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 17 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 18 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 17 _
      IsaWitness.Forms.Impl.Forms.AddSubImm.Add.data rfl
    (by decide +kernel) _ _ _
        (IsaWitness.Forms.Impl.Forms.AddSubImm.writeResult false false x19)
    (IsaWitness.Forms.Impl.Forms.AddSubImm.resultFootprint false x19) x19
        enc_19
    (SvebM1b.btiCases_shape _ _ _ x19 _ _ _ (CardW11.addImm_prog x19) real)
    (KitL1.addSubImm_hW false false x19) 29 (fun u => (KitL1.addSubImmU false x19 u).1)
    (KitL1.addSubImm_hWg false false x19) KitL1.userNZCV (KitL1.addSubImm_hWf_keep false x19)
    (KitL1.addSubImm_hK false false x19 (Or.inl (by decide))) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 17 hInv hR hav_19 hcyc hout
    ?_ rfl (fun _ => rfl) (fun h => absurd h (by decide))⟩
  rw [x19_val]
  show s.regs.gpr.setIfInBounds 29 (s.regs.SP_EL0 + 0#64) = _
  rw [hInv.sp, hInv.gpr, BitVec.add_zero]
  rfl

/-- **Trace step 18** (`mov w0, #40`, word 20). -/
theorem hM18 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 18 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 19 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 18 _
      IsaWitness.Forms.Impl.Forms.MoveWide.Movz.data rfl
    (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.MoveWide.writeResult .MoveWideOp_Z x20)
    (IsaWitness.Forms.Impl.Forms.MoveWide.footprint x20) x20 enc_20
    (SvebM1b.btiCases_shape _ _ _ x20 _ _ _ (KitL1.moveWide_prog _ x20 (by decide +kernel)) real)
    (fun r => KitL1.moveWide_hW _ _ r) 0 (fun u => KitL1.moveWideG .MoveWideOp_Z x20 (KitL1.gprVec
        u))
    (KitL1.hWg_of_gpr _ 0 (fun g => KitL1.moveWideG .MoveWideOp_Z x20 g)
      (fun r => KitL1.moveWide_hWg _ _ r))
    KitL1.userNZCV
    (KitL1.hWf_keep (IsaWitness.Forms.Impl.Forms.MoveWide.writeResult .MoveWideOp_Z x20)
      (fun r => (KitL1.moveWide_kept _ _ r).1))
    (fun r => (KitL1.moveWide_kept _ _ r).2) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 18 hInv hR hav_20 hcyc hout
    ?_ rfl (fun _ => rfl) (fun h => absurd h (by decide))⟩
  rw [x20_val, hInv.gpr]
  rfl

/-- **Trace step 19** (`orr x20, x8, x9, lsl #32`, word 21). -/
theorem hM19 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 19 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 20 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 19 _
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x21))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x21)) x21 enc_21
    (SvebM1b.btiCases_shape _ _ _ x21 _ _ _ x21_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 20 (fun u => orrV x21 (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 20 (fun g => orrV x21 g)
      (KitL1.logical_hWgA .LogicalOp_ORR false false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x21)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x21))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 19 hInv hR hav_21 hcyc hout
    ?_ rfl (fun _ => rfl) (fun h => absurd h (by decide))⟩
  rw [KitL1.gprVec_projRegs, x21_val, hInv.gpr, e.g19_8, e.g19_9]
  rfl

/-- **Trace step 20** (`orr x21, x10, x11, lsl #32`, word 22). -/
theorem hM20 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 20 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 21 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 20 _
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x22))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x22)) x22 enc_22
    (SvebM1b.btiCases_shape _ _ _ x22 _ _ _ x22_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 21 (fun u => orrV x22 (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 21 (fun g => orrV x22 g)
      (KitL1.logical_hWgA .LogicalOp_ORR false false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x22)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x22))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 20 hInv hR hav_22 hcyc hout
    ?_ rfl (fun _ => rfl) (fun h => absurd h (by decide))⟩
  rw [KitL1.gprVec_projRegs, x22_val, hInv.gpr, e.g20_10, e.g20_11]
  rfl

/-- **Trace step 21** (`orr x22, x12, x13, lsl #32`, word 23). -/
theorem hM21 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 21 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 22 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 21 _
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x23))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x23)) x23 enc_23
    (SvebM1b.btiCases_shape _ _ _ x23 _ _ _ x23_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 22 (fun u => orrV x23 (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 22 (fun g => orrV x23 g)
      (KitL1.logical_hWgA .LogicalOp_ORR false false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x23)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x23))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 21 hInv hR hav_23 hcyc hout
    ?_ rfl (fun _ => rfl) (fun h => absurd h (by decide))⟩
  rw [KitL1.gprVec_projRegs, x23_val, hInv.gpr, e.g21_12, e.g21_13]
  rfl

/-- **Trace step 22** (`orr x23, x14, x15, lsl #32`, word 24). -/
theorem hM22 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 22 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 23 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 22 _
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x24))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x24)) x24 enc_24
    (SvebM1b.btiCases_shape _ _ _ x24 _ _ _ x24_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 23 (fun u => orrV x24 (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 23 (fun g => orrV x24 g)
      (KitL1.logical_hWgA .LogicalOp_ORR false false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x24)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x24))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 22 hInv hR hav_24 hcyc hout
    ?_ rfl (fun _ => rfl) (fun h => absurd h (by decide))⟩
  rw [KitL1.gprVec_projRegs, x24_val, hInv.gpr, e.g22_14, e.g22_15]
  rfl

end HM

end IsaWitness.Release.Function.IsCanonical.Main
