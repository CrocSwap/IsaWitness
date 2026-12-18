/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Function.IsCanonical.RegCycle
public import IsaWitness.Release.Function.IsCanonical.Avoid0
public import IsaWitness.Release.Function.IsCanonical.Avoid1
public import IsaWitness.Release.Function.IsCanonical.Avoid2
public import IsaWitness.Release.Export.KitL1Bits
/-!
# `Release.Function.IsCanonical.Orr`: the early exit's `orr` steps (D2496 Ph1)

The seven 64-bit `orr` (shifted register, shift 0) words that fold the eight limb slots into `x16`
(steps 3, 4, 5, 7, 8, 9, 10) and the 32-bit `mov w0, wzr` (step 13): each is a `Step.nzcvStep`
with the logical write package, its value by `simp` at the word's fields, and `hM_reg`.
-/
@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.LineCert
open IsaWitness.Release.Export.CycleKeepsUserSplitPT IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
namespace IsaWitness.Release.Function.IsCanonical
open IsaWitness.Release.Export IsaWitness.Release.Export.CalleeSummary
open IsaWitness.Release.TwoRun.CalleeSummary
set_option linter.unusedSectionVars false
set_option autoImplicit false


theorem x3_prog :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec .LogicalOp_ORR false false
        IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands).prog x3 =
      SvebM1b.regProg IsaWitness.Forms.Impl.Forms.LogicalShift.sites
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x3))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x3)) := rfl

theorem x4_prog :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec .LogicalOp_ORR false false
        IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands).prog x4 =
      SvebM1b.regProg IsaWitness.Forms.Impl.Forms.LogicalShift.sites
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4)) := rfl

theorem x5_prog :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec .LogicalOp_ORR false false
        IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands).prog x5 =
      SvebM1b.regProg IsaWitness.Forms.Impl.Forms.LogicalShift.sites
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5)) := rfl

theorem x7_prog :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec .LogicalOp_ORR false false
        IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands).prog x7 =
      SvebM1b.regProg IsaWitness.Forms.Impl.Forms.LogicalShift.sites
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x7))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x7)) := rfl

theorem x8_prog :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec .LogicalOp_ORR false false
        IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands).prog x8 =
      SvebM1b.regProg IsaWitness.Forms.Impl.Forms.LogicalShift.sites
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x8))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x8)) := rfl

theorem x9_prog :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec .LogicalOp_ORR false false
        IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands).prog x9 =
      SvebM1b.regProg IsaWitness.Forms.Impl.Forms.LogicalShift.sites
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x9))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x9)) := rfl

theorem x10_prog :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec .LogicalOp_ORR false false
        IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands).prog x10 =
      SvebM1b.regProg IsaWitness.Forms.Impl.Forms.LogicalShift.sites
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x10))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x10)) := rfl

theorem x13_prog :
    (IsaWitness.Forms.Impl.Forms.LogicalShift.execSpec .LogicalOp_ORR false false
        IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands).prog x13 =
      SvebM1b.regProg IsaWitness.Forms.Impl.Forms.LogicalShift.sites
        (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x13))
        (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
            (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x13)) := rfl

private theorem shl0 {w : Nat} (x : BitVec w) : x <<< (0 : Int) = x := by
  show BitVec.shiftLeft x 0 = x
  exact BitVec.shiftLeft_zero x

private theorem lsl0 : IsaWitness.Forms.Impl.Forms.AddSubShift.decShift 0#2 = .ShiftType_LSL := rfl

/-- The `ORR` result at fields `x`. -/
abbrev orrV (x : IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.Fields) (g : Vector (BitVec 64) 31) :
    BitVec 64 :=
  (IsaWitness.Forms.Impl.Forms.LogicalShift.result .LogicalOp_ORR false
      (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x) (KitL1.onGpr
      g)).1

theorem x3_val (g : Vector (BitVec 64) 31) : orrV x3 g = g[8] ||| g[9] := by
  simp [orrV, IsaWitness.Forms.Impl.Forms.LogicalShift.result, x3,
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, KitL1.rd64_G, KitL1.rd64G, KitL1.onGpr,
    IsaWitness.Forms.Impl.Forms.LogicalShift.value, IsaWitness.Forms.Impl.Forms.VariableShift.shift,
    IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    lsl0, shl0]

theorem x4_val (g : Vector (BitVec 64) 31) : orrV x4 g = g[10] ||| g[11] := by
  simp [orrV, IsaWitness.Forms.Impl.Forms.LogicalShift.result, x4,
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, KitL1.rd64_G, KitL1.rd64G, KitL1.onGpr,
    IsaWitness.Forms.Impl.Forms.LogicalShift.value, IsaWitness.Forms.Impl.Forms.VariableShift.shift,
    IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    lsl0, shl0]

theorem x5_val (g : Vector (BitVec 64) 31) : orrV x5 g = g[15] ||| g[16] := by
  simp [orrV, IsaWitness.Forms.Impl.Forms.LogicalShift.result, x5,
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, KitL1.rd64_G, KitL1.rd64G, KitL1.onGpr,
    IsaWitness.Forms.Impl.Forms.LogicalShift.value, IsaWitness.Forms.Impl.Forms.VariableShift.shift,
    IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    lsl0, shl0]

theorem x7_val (g : Vector (BitVec 64) 31) : orrV x7 g = g[12] ||| g[13] := by
  simp [orrV, IsaWitness.Forms.Impl.Forms.LogicalShift.result, x7,
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, KitL1.rd64_G, KitL1.rd64G, KitL1.onGpr,
    IsaWitness.Forms.Impl.Forms.LogicalShift.value, IsaWitness.Forms.Impl.Forms.VariableShift.shift,
    IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    lsl0, shl0]

theorem x8_val (g : Vector (BitVec 64) 31) : orrV x8 g = g[17] ||| g[14] := by
  simp [orrV, IsaWitness.Forms.Impl.Forms.LogicalShift.result, x8,
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, KitL1.rd64_G, KitL1.rd64G, KitL1.onGpr,
    IsaWitness.Forms.Impl.Forms.LogicalShift.value, IsaWitness.Forms.Impl.Forms.VariableShift.shift,
    IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    lsl0, shl0]

theorem x9_val (g : Vector (BitVec 64) 31) : orrV x9 g = g[16] ||| g[17] := by
  simp [orrV, IsaWitness.Forms.Impl.Forms.LogicalShift.result, x9,
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, KitL1.rd64_G, KitL1.rd64G, KitL1.onGpr,
    IsaWitness.Forms.Impl.Forms.LogicalShift.value, IsaWitness.Forms.Impl.Forms.VariableShift.shift,
    IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    lsl0, shl0]

theorem x10_val (g : Vector (BitVec 64) 31) : orrV x10 g = g[16] ||| g[15] := by
  simp [orrV, IsaWitness.Forms.Impl.Forms.LogicalShift.result, x10,
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, KitL1.rd64_G, KitL1.rd64G, KitL1.onGpr,
    IsaWitness.Forms.Impl.Forms.LogicalShift.value, IsaWitness.Forms.Impl.Forms.VariableShift.shift,
    IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    lsl0, shl0]

theorem x13_val (g : Vector (BitVec 64) 31) : orrV x13 g = 0#64 := by
  simp [orrV, IsaWitness.Forms.Impl.Forms.LogicalShift.result, x13,
    IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands, KitL1.rd32_G, KitL1.rd32G, KitL1.onGpr,
    IsaWitness.Forms.Impl.Forms.LogicalShift.value, IsaWitness.Forms.Impl.Forms.VariableShift.shift,
    IsaWitness.Forms.Impl.Forms.LogicalImm.applyOp, IsaWitness.Forms.Impl.Forms.AddSubImm.opnd2,
    IsaWitness.ModelIface.SailEq.zeroExtend_eq, lsl0, shl0]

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


/-- **Trace step 3** (`orr`). -/
theorem hM3 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 3 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 4 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 3 _
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x3))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x3)) x3 enc_3
    (SvebM1b.btiCases_shape _ _ _ x3 _ _ _ x3_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 15 (fun u => orrV x3 (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 15 (fun g => orrV x3 g)
      (KitL1.logical_hWgA .LogicalOp_ORR false false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x3)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands
        x3))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 3 hInv hR hav_3 hcyc hout
    ?_ (fun h => absurd h (by decide))⟩
  rw [KitL1.gprVec_projRegs, x3_val, hInv.gpr, e.g3_8, e.g3_9]
  rfl

/-- **Trace step 4** (`orr`). -/
theorem hM4 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 4 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 5 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 4 _
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4)) x4 enc_4
    (SvebM1b.btiCases_shape _ _ _ x4 _ _ _ x4_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 16 (fun u => orrV x4 (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 16 (fun g => orrV x4 g)
      (KitL1.logical_hWgA .LogicalOp_ORR false false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x4)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands
        x4))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 4 hInv hR hav_4 hcyc hout
    ?_ (fun h => absurd h (by decide))⟩
  rw [KitL1.gprVec_projRegs, x4_val, hInv.gpr, e.g4_10, e.g4_11]
  rfl

/-- **Trace step 5** (`orr`). -/
theorem hM5 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 5 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 6 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 5 _
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5)) x5 enc_5
    (SvebM1b.btiCases_shape _ _ _ x5 _ _ _ x5_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 16 (fun u => orrV x5 (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 16 (fun g => orrV x5 g)
      (KitL1.logical_hWgA .LogicalOp_ORR false false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x5)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands
        x5))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 5 hInv hR hav_5 hcyc hout
    ?_ (fun h => absurd h (by decide))⟩
  rw [KitL1.gprVec_projRegs, x5_val, hInv.gpr, e.g5_15, e.g5_16]
  rfl

/-- **Trace step 7** (`orr`). -/
theorem hM7 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 7 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 8 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 7 _
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x7))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x7)) x7 enc_7
    (SvebM1b.btiCases_shape _ _ _ x7 _ _ _ x7_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 17 (fun u => orrV x7 (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 17 (fun g => orrV x7 g)
      (KitL1.logical_hWgA .LogicalOp_ORR false false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x7)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands
        x7))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 7 hInv hR hav_7 hcyc hout
    ?_ (fun h => absurd h (by decide))⟩
  rw [KitL1.gprVec_projRegs, x7_val, hInv.gpr, e.g7_12, e.g7_13]
  rfl

/-- **Trace step 8** (`orr`). -/
theorem hM8 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 8 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 9 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 8 _
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x8))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x8)) x8 enc_8
    (SvebM1b.btiCases_shape _ _ _ x8 _ _ _ x8_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 17 (fun u => orrV x8 (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 17 (fun g => orrV x8 g)
      (KitL1.logical_hWgA .LogicalOp_ORR false false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x8)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands
        x8))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 8 hInv hR hav_8 hcyc hout
    ?_ (fun h => absurd h (by decide))⟩
  rw [KitL1.gprVec_projRegs, x8_val, hInv.gpr, e.g8_17, e.g8_14]
  rfl

/-- **Trace step 9** (`orr`). -/
theorem hM9 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 9 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 10 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 9 _
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x9))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x9)) x9 enc_9
    (SvebM1b.btiCases_shape _ _ _ x9 _ _ _ x9_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 16 (fun u => orrV x9 (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 16 (fun g => orrV x9 g)
      (KitL1.logical_hWgA .LogicalOp_ORR false false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x9)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands
        x9))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 9 hInv hR hav_9 hcyc hout
    ?_ (fun h => absurd h (by decide))⟩
  rw [KitL1.gprVec_projRegs, x9_val, hInv.gpr, e.g9_16, e.g9_17]
  rfl

/-- **Trace step 10** (`orr`). -/
theorem hM10 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 10 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 11 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 10 _
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands
        x10))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x10)) x10 enc_10
    (SvebM1b.btiCases_shape _ _ _ x10 _ _ _ x10_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 16 (fun u => orrV x10 (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 16 (fun g => orrV x10 g)
      (KitL1.logical_hWgA .LogicalOp_ORR false false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x10)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands
        x10))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 10 hInv hR hav_10 hcyc hout
    ?_ (fun h => absurd h (by decide))⟩
  rw [KitL1.gprVec_projRegs, x10_val, hInv.gpr, e.g10_16, e.g10_15]
  rfl

/-- **Trace step 13** (`mov w0, wzr`). -/
theorem hM13 (e : Ent) (hok : e.Ok) (s0 s t : State)
    (hT : TInv I hI (real := real) invF words Site (Inv e s0) 13 s)
    (hcyc : UserCycle real invF s t) : t.regs._PC = s.regs._PC + 4#64 ∧ Inv e s0 14 t := by
  obtain ⟨hInv, hR, -⟩ := hT
  have hout := Step.nzcvStep I hI invF words Site hCL hS4 hP hClean hDraws 13 _
      IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.data rfl (by decide +kernel) _ _ _
    (IsaWitness.Forms.Impl.Forms.LogicalShift.writeResult .LogicalOp_ORR false false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands
        x13))
    (IsaWitness.Forms.Impl.Forms.LogicalShift.footprint false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x13)) x13 enc_13
    (SvebM1b.btiCases_shape _ _ _ x13 _ _ _ x13_prog real)
    (fun r => KitL1.flagWrite_hW _ _ _ _ r) 0 (fun u => orrV x13 (KitL1.gprVec u))
    (KitL1.hWg_of_gpr _ 0 (fun g => orrV x13 g)
      (KitL1.logical_hWgA .LogicalOp_ORR false false
          (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands x13)))
    KitL1.userNZCV (KitL1.logical_hWf_keep .LogicalOp_ORR false
        (IsaWitness.Forms.Impl.Forms.LogicalShift.Orr.operands
        x13))
    (fun r => KitL1.flagWrite_kept _ _ _ _ r) (fun u h => h) s t hR hcyc
  refine ⟨hout.1, hM_reg I hI hCL hS4 hP hClean hDraws e hok s0 s t 13 hInv hR hav_13 hcyc hout
    ?_ (fun h => absurd h (by decide))⟩
  rw [KitL1.gprVec_projRegs, x13_val, hInv.gpr]
  rfl

end HM

end IsaWitness.Release.Function.IsCanonical
