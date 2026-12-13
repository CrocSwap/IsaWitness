/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ProgramBtt
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ProgramBtt
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarBitwiseNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.ScalarIntegerNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.GuardedScalarNoME
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! Branch-state preservation for ordinary integer decoder programs. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.LocAlg
namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

private theorem gprResult_controls (dst : BitVec 5) :
    PreservesDecodeControls (GprResult.footprint dst) := by
  unfold PreservesDecodeControls GprResult.footprint
  by_cases slot : dst.toNat < 31 <;> simp [slot, overlap]

private theorem addSubDst_controls (flags : Bool) (dst : BitVec 5) :
    PreservesDecodeControls (Forms.AddSubImm.dstFootprint flags dst) := by
  unfold PreservesDecodeControls Forms.AddSubImm.dstFootprint
  cases flags <;> by_cases slot : dst.toNat < 31 <;> simp [slot, overlap]

private theorem append_controls {a b : List Loc}
    (left : PreservesDecodeControls a) (right : PreservesDecodeControls b) :
    PreservesDecodeControls (a ++ b) := by
  intro l mem
  exact (List.mem_append.1 mem).elim (left l) (right l)

local macro "scalar_certificate" : tactic => `(tactic|
  repeat' (first
    | exact DecoderProgram.done
    | apply DecoderProgram.bump
    | apply DecoderProgram.skip
    | apply DecoderProgram.setRegs
    | apply DecoderProgram.test
    | (apply DecoderProgram.raise; intro; rfl)
    | (apply DecoderProgram.peek; intro)
    | exact gprResult_controls _
    | exact addSubDst_controls _ _
    | apply append_controls
    | (unfold PreservesDecodeControls; simp [overlap]; done)
    | split))

theorem addImm_btt {real : Type} [SailReal real] (x : Forms.AddSubImm.Fields) (s : State)
    (ready : UserReady Forms.AddSubImm.Add.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3924] {s with regs := Register.SEE.set Forms.AddSubImm.Add.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Add.encode x)) s := by
  refine scalarProgram_btt Forms.AddSubImm.Add.decode_eq (Forms.AddSubImm.execSpec_eq false false) x
      ?_ s ready step taken
  simp only [Forms.AddSubImm.execSpec, Forms.AddSubImm.execProg, BtiStep.bumps,
             Forms.AddSubImm.resultFootprint, Forms.AddSubImm.dstFootprint]
  scalar_certificate


theorem addsImm_btt {real : Type} [SailReal real] (x : Forms.AddSubImm.Fields) (s : State)
    (ready : UserReady Forms.AddSubImm.Adds.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3925] {s with regs := Register.SEE.set Forms.AddSubImm.Adds.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Adds.encode x)) s := by
  refine scalarProgram_btt Forms.AddSubImm.Adds.decode_eq (Forms.AddSubImm.execSpec_eq true false) x
      ?_ s ready step taken
  simp only [Forms.AddSubImm.execSpec, Forms.AddSubImm.execProg, BtiStep.bumps,
             Forms.AddSubImm.resultFootprint, Forms.AddSubImm.dstFootprint]
  scalar_certificate


theorem subImm_btt {real : Type} [SailReal real] (x : Forms.AddSubImm.Fields) (s : State)
    (ready : UserReady Forms.AddSubImm.Sub.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3926] {s with regs := Register.SEE.set Forms.AddSubImm.Sub.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Sub.encode x)) s := by
  refine scalarProgram_btt Forms.AddSubImm.Sub.decode_eq (Forms.AddSubImm.execSpec_eq false true) x
      ?_ s ready step taken
  simp only [Forms.AddSubImm.execSpec, Forms.AddSubImm.execProg, BtiStep.bumps,
             Forms.AddSubImm.resultFootprint, Forms.AddSubImm.dstFootprint]
  scalar_certificate


theorem subsImm_btt {real : Type} [SailReal real] (x : Forms.AddSubImm.Fields) (s : State)
    (ready : UserReady Forms.AddSubImm.Subs.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3927] {s with regs := Register.SEE.set Forms.AddSubImm.Subs.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.AddSubImm.Subs.encode x)) s := by
  refine scalarProgram_btt Forms.AddSubImm.Subs.decode_eq (Forms.AddSubImm.execSpec_eq true true) x
      ?_ s ready step taken
  simp only [Forms.AddSubImm.execSpec, Forms.AddSubImm.execProg, BtiStep.bumps,
             Forms.AddSubImm.resultFootprint, Forms.AddSubImm.dstFootprint]
  scalar_certificate


theorem addShift_btt {real : Type} [SailReal real] (x : Forms.AddSubShift.Fields) (s : State)
    (ready : UserReady Forms.AddSubShift.Add.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubShift.Add.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Add.encode x)) s := by
  refine scalarProgram_btt Forms.AddSubShift.Add.decode_eq
      (Forms.AddSubShift.execSpec_eq false false) x ?_ s ready step taken
  simp only [Forms.AddSubShift.execSpec, Forms.AddSubShift.execProg, BtiStep.bumps]
  scalar_certificate


theorem addsShift_btt {real : Type} [SailReal real] (x : Forms.AddSubShift.Fields) (s : State)
    (ready : UserReady Forms.AddSubShift.Adds.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubShift.Adds.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Adds.encode x)) s := by
  refine scalarProgram_btt Forms.AddSubShift.Adds.decode_eq
      (Forms.AddSubShift.execSpec_eq true false) x ?_ s ready step taken
  simp only [Forms.AddSubShift.execSpec, Forms.AddSubShift.execProg, BtiStep.bumps]
  scalar_certificate


theorem subShift_btt {real : Type} [SailReal real] (x : Forms.AddSubShift.Fields) (s : State)
    (ready : UserReady Forms.AddSubShift.Sub.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubShift.Sub.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Sub.encode x)) s := by
  refine scalarProgram_btt Forms.AddSubShift.Sub.decode_eq
      (Forms.AddSubShift.execSpec_eq false true) x ?_ s ready step taken
  simp only [Forms.AddSubShift.execSpec, Forms.AddSubShift.execProg, BtiStep.bumps]
  scalar_certificate


theorem subsShift_btt {real : Type} [SailReal real] (x : Forms.AddSubShift.Fields) (s : State)
    (ready : UserReady Forms.AddSubShift.Subs.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubShift.Subs.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.AddSubShift.Subs.encode x)) s := by
  refine scalarProgram_btt Forms.AddSubShift.Subs.decode_eq
      (Forms.AddSubShift.execSpec_eq true true) x ?_ s ready step taken
  simp only [Forms.AddSubShift.execSpec, Forms.AddSubShift.execProg, BtiStep.bumps]
  scalar_certificate


theorem movk_btt {real : Type} [SailReal real] (x : Forms.MoveWide.Fields) (s : State)
    (ready : UserReady Forms.MoveWide.Movk.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [4659] {s with regs := Register.SEE.set Forms.MoveWide.Movk.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.MoveWide.Movk.encode x)) s := by
  refine scalarProgram_btt Forms.MoveWide.Movk.decode_eq (Forms.MoveWide.exec_eq .MoveWideOp_K) x ?_
      s ready step taken
  simp only [Forms.MoveWide.execSpec, Forms.MoveWide.execProg, BtiStep.bumps,
             Forms.MoveWide.footprint]
  scalar_certificate


theorem movz_btt {real : Type} [SailReal real] (x : Forms.MoveWide.Fields) (s : State)
    (ready : UserReady Forms.MoveWide.Movz.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [4661] {s with regs := Register.SEE.set Forms.MoveWide.Movz.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.MoveWide.Movz.encode x)) s := by
  refine scalarProgram_btt Forms.MoveWide.Movz.decode_eq (Forms.MoveWide.exec_eq .MoveWideOp_Z) x ?_
      s ready step taken
  simp only [Forms.MoveWide.execSpec, Forms.MoveWide.execProg, BtiStep.bumps,
             Forms.MoveWide.footprint]
  scalar_certificate


theorem andShift_btt {real : Type} [SailReal real] (x : Forms.LogicalShift.And.Fields) (s : State)
    (ready : UserReady Forms.LogicalShift.And.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3958, 3959] {s with regs := Register.SEE.set Forms.LogicalShift.And.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.And.encode x)) s := by
  refine scalarProgram_btt Forms.LogicalShift.And.decode_eq
      (Forms.LogicalShift.exec_eq .LogicalOp_AND false false Forms.LogicalShift.And.operands) x ?_ s
          ready step taken
  simp only [Forms.LogicalShift.execSpec, Forms.LogicalShift.execProg, BtiStep.bumps,
             Forms.LogicalShift.footprint]
  scalar_certificate


theorem orrShift_btt {real : Type} [SailReal real] (x : Forms.LogicalShift.Orr.Fields) (s : State)
    (ready : UserReady Forms.LogicalShift.Orr.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3972, 3973] {s with regs := Register.SEE.set Forms.LogicalShift.Orr.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Orr.encode x)) s := by
  refine scalarProgram_btt Forms.LogicalShift.Orr.decode_eq
      (Forms.LogicalShift.exec_eq .LogicalOp_ORR false false Forms.LogicalShift.Orr.operands) x ?_ s
          ready step taken
  simp only [Forms.LogicalShift.execSpec, Forms.LogicalShift.execProg, BtiStep.bumps,
             Forms.LogicalShift.footprint]
  scalar_certificate


theorem madd_btt {real : Type} [SailReal real] (x : Forms.Multiply.Madd.Fields) (s : State)
    (ready : UserReady Forms.Multiply.Madd.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Multiply.Madd.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Madd.encode x)) s := by
  refine scalarProgram_btt Forms.Multiply.Madd.decode_eq
      (Forms.Multiply.exec_eq Forms.Multiply.Madd.op Forms.Multiply.Madd.operands) x ?_ s ready step
          taken
  simp only [Forms.Multiply.execSpec, Forms.Multiply.execProg, BtiStep.bumps,
             Forms.Multiply.footprint]
  scalar_certificate


theorem umaddl_btt {real : Type} [SailReal real] (x : Forms.Multiply.Umaddl.Fields) (s : State)
    (ready : UserReady Forms.Multiply.Umaddl.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Multiply.Umaddl.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Umaddl.encode x)) s := by
  refine scalarProgram_btt Forms.Multiply.Umaddl.decode_eq
      (Forms.Multiply.exec_eq Forms.Multiply.Umaddl.op Forms.Multiply.Umaddl.operands) x ?_ s ready
          step taken
  simp only [Forms.Multiply.execSpec, Forms.Multiply.execProg, BtiStep.bumps,
             Forms.Multiply.footprint]
  scalar_certificate


theorem andsShift_btt {real : Type} [SailReal real] (x : Forms.LogicalShift.Ands.Fields) (s : State)
    (ready : UserReady Forms.LogicalShift.Ands.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3960, 3961] {s with regs := Register.SEE.set Forms.LogicalShift.Ands.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Ands.encode x)) s := by
  refine scalarProgram_btt Forms.LogicalShift.Ands.decode_eq
      (Forms.LogicalShift.exec_eq .LogicalOp_AND false true Forms.LogicalShift.Ands.operands) x ?_ s
          ready step taken
  simp only [Forms.LogicalShift.execSpec, Forms.LogicalShift.execProg, BtiStep.bumps,
             Forms.LogicalShift.footprint]
  scalar_certificate


theorem bicShift_btt {real : Type} [SailReal real] (x : Forms.LogicalShift.Bic.Fields) (s : State)
    (ready : UserReady Forms.LogicalShift.Bic.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3962, 3963] {s with regs := Register.SEE.set Forms.LogicalShift.Bic.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Bic.encode x)) s := by
  refine scalarProgram_btt Forms.LogicalShift.Bic.decode_eq
      (Forms.LogicalShift.exec_eq .LogicalOp_AND true false Forms.LogicalShift.Bic.operands) x ?_ s
          ready step taken
  simp only [Forms.LogicalShift.execSpec, Forms.LogicalShift.execProg, BtiStep.bumps,
             Forms.LogicalShift.footprint]
  scalar_certificate


theorem bicsShift_btt {real : Type} [SailReal real] (x : Forms.LogicalShift.Bics.Fields) (s : State)
    (ready : UserReady Forms.LogicalShift.Bics.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3964, 3965] {s with regs := Register.SEE.set Forms.LogicalShift.Bics.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Bics.encode x)) s := by
  refine scalarProgram_btt Forms.LogicalShift.Bics.decode_eq
      (Forms.LogicalShift.exec_eq .LogicalOp_AND true true Forms.LogicalShift.Bics.operands) x ?_ s
          ready step taken
  simp only [Forms.LogicalShift.execSpec, Forms.LogicalShift.execProg, BtiStep.bumps,
             Forms.LogicalShift.footprint]
  scalar_certificate


theorem eonShift_btt {real : Type} [SailReal real] (x : Forms.LogicalShift.Eon.Fields) (s : State)
    (ready : UserReady Forms.LogicalShift.Eon.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3966, 3967] {s with regs := Register.SEE.set Forms.LogicalShift.Eon.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Eon.encode x)) s := by
  refine scalarProgram_btt Forms.LogicalShift.Eon.decode_eq
      (Forms.LogicalShift.exec_eq .LogicalOp_EOR true false Forms.LogicalShift.Eon.operands) x ?_ s
          ready step taken
  simp only [Forms.LogicalShift.execSpec, Forms.LogicalShift.execProg, BtiStep.bumps,
             Forms.LogicalShift.footprint]
  scalar_certificate


theorem eorShift_btt {real : Type} [SailReal real] (x : Forms.LogicalShift.Eor.Fields) (s : State)
    (ready : UserReady Forms.LogicalShift.Eor.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3968, 3969] {s with regs := Register.SEE.set Forms.LogicalShift.Eor.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Eor.encode x)) s := by
  refine scalarProgram_btt Forms.LogicalShift.Eor.decode_eq
      (Forms.LogicalShift.exec_eq .LogicalOp_EOR false false Forms.LogicalShift.Eor.operands) x ?_ s
          ready step taken
  simp only [Forms.LogicalShift.execSpec, Forms.LogicalShift.execProg, BtiStep.bumps,
             Forms.LogicalShift.footprint]
  scalar_certificate


theorem ornShift_btt {real : Type} [SailReal real] (x : Forms.LogicalShift.Orn.Fields) (s : State)
    (ready : UserReady Forms.LogicalShift.Orn.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3970, 3971] {s with regs := Register.SEE.set Forms.LogicalShift.Orn.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.LogicalShift.Orn.encode x)) s := by
  refine scalarProgram_btt Forms.LogicalShift.Orn.decode_eq
      (Forms.LogicalShift.exec_eq .LogicalOp_ORR true false Forms.LogicalShift.Orn.operands) x ?_ s
          ready step taken
  simp only [Forms.LogicalShift.execSpec, Forms.LogicalShift.execProg, BtiStep.bumps,
             Forms.LogicalShift.footprint]
  scalar_certificate


theorem movn_btt {real : Type} [SailReal real] (x : Forms.MoveWide.Fields) (s : State)
    (ready : UserReady Forms.MoveWide.Movn.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [4660] {s with regs := Register.SEE.set Forms.MoveWide.Movn.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.MoveWide.Movn.encode x)) s := by
  refine scalarProgram_btt Forms.MoveWide.Movn.decode_eq (Forms.MoveWide.exec_eq .MoveWideOp_N) x ?_
      s ready step taken
  simp only [Forms.MoveWide.execSpec, Forms.MoveWide.execProg, BtiStep.bumps,
             Forms.MoveWide.footprint]
  scalar_certificate


theorem rbit_btt {real : Type} [SailReal real] (x : Forms.Reversal.Rbit.Fields) (s : State)
    (ready : UserReady Forms.Reversal.Rbit.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Reversal.Rbit.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Reversal.Rbit.encode x)) s := by
  refine scalarProgram_btt Forms.Reversal.Rbit.decode_eq
      (Forms.Reversal.Bit.exec_eq Forms.Reversal.Rbit.operands) x ?_ s ready step taken
  simp only [Forms.Reversal.Bit.execSpec, BtiStep.bumps]
  scalar_certificate


theorem rev_btt {real : Type} [SailReal real] (x : Forms.Reversal.Rev.Fields) (s : State)
    (ready : UserReady Forms.Reversal.Rev.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Reversal.Rev.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Reversal.Rev.encode x)) s := by
  refine scalarProgram_btt Forms.Reversal.Rev.decode_eq
      (Forms.Reversal.Byte.exec_eq Forms.Reversal.Rev.operands) x ?_ s ready step taken
  simp only [Forms.Reversal.Byte.execSpec, Forms.Reversal.Byte.execProg, BtiStep.bumps]
  scalar_certificate


theorem rev16_btt {real : Type} [SailReal real] (x : Forms.Reversal.Rev16.Fields) (s : State)
    (ready : UserReady Forms.Reversal.Rev16.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Reversal.Rev16.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Reversal.Rev16.encode x)) s := by
  refine scalarProgram_btt Forms.Reversal.Rev16.decode_eq
      (Forms.Reversal.Byte.exec_eq Forms.Reversal.Rev16.operands) x ?_ s ready step taken
  simp only [Forms.Reversal.Byte.execSpec, Forms.Reversal.Byte.execProg, BtiStep.bumps]
  scalar_certificate


theorem adcs_btt {real : Type} [SailReal real] (x : Forms.AddSubCarry.Adcs.Fields) (s : State)
    (ready : UserReady Forms.AddSubCarry.Adcs.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubCarry.Adcs.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Adcs.encode x)) s := by
  refine scalarProgram_btt Forms.AddSubCarry.Adcs.decode_eq
      (Forms.AddSubCarry.exec_eq true false Forms.AddSubCarry.Adcs.operands) x ?_ s ready step taken
  simp only [Forms.AddSubCarry.execSpec, Forms.AddSubCarry.execProg, BtiStep.bumps,
             Forms.AddSubCarry.footprint]
  scalar_certificate


theorem adc_btt {real : Type} [SailReal real] (x : Forms.AddSubCarry.Adc.Fields) (s : State)
    (ready : UserReady Forms.AddSubCarry.Adc.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubCarry.Adc.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Adc.encode x)) s := by
  refine scalarProgram_btt Forms.AddSubCarry.Adc.decode_eq
      (Forms.AddSubCarry.exec_eq false false Forms.AddSubCarry.Adc.operands) x ?_ s ready step taken
  simp only [Forms.AddSubCarry.execSpec, Forms.AddSubCarry.execProg, BtiStep.bumps,
             Forms.AddSubCarry.footprint]
  scalar_certificate


theorem sbc_btt {real : Type} [SailReal real] (x : Forms.AddSubCarry.Sbc.Fields) (s : State)
    (ready : UserReady Forms.AddSubCarry.Sbc.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubCarry.Sbc.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Sbc.encode x)) s := by
  refine scalarProgram_btt Forms.AddSubCarry.Sbc.decode_eq
      (Forms.AddSubCarry.exec_eq false true Forms.AddSubCarry.Sbc.operands) x ?_ s ready step taken
  simp only [Forms.AddSubCarry.execSpec, Forms.AddSubCarry.execProg, BtiStep.bumps,
             Forms.AddSubCarry.footprint]
  scalar_certificate


theorem sbcs_btt {real : Type} [SailReal real] (x : Forms.AddSubCarry.Sbcs.Fields) (s : State)
    (ready : UserReady Forms.AddSubCarry.Sbcs.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubCarry.Sbcs.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.AddSubCarry.Sbcs.encode x)) s := by
  refine scalarProgram_btt Forms.AddSubCarry.Sbcs.decode_eq
      (Forms.AddSubCarry.exec_eq true true Forms.AddSubCarry.Sbcs.operands) x ?_ s ready step taken
  simp only [Forms.AddSubCarry.execSpec, Forms.AddSubCarry.execProg, BtiStep.bumps,
             Forms.AddSubCarry.footprint]
  scalar_certificate


theorem add_btt {real : Type} [SailReal real] (x : Forms.AddSubExtend.Add.Fields) (s : State)
    (ready : UserReady Forms.AddSubExtend.Add.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubExtend.Add.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.AddSubExtend.Add.encode x)) s := by
  refine scalarProgram_btt Forms.AddSubExtend.Add.decode_eq
      (Forms.AddSubExtend.exec_eq false false Forms.AddSubExtend.Add.operands) x ?_ s ready step
          taken
  simp only [Forms.AddSubExtend.execSpec, Forms.AddSubExtend.execProg, BtiStep.bumps,
             Forms.AddSubExtend.footprint]
  scalar_certificate


theorem sub_btt {real : Type} [SailReal real] (x : Forms.AddSubExtend.Sub.Fields) (s : State)
    (ready : UserReady Forms.AddSubExtend.Sub.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubExtend.Sub.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.AddSubExtend.Sub.encode x)) s := by
  refine scalarProgram_btt Forms.AddSubExtend.Sub.decode_eq
      (Forms.AddSubExtend.exec_eq false true Forms.AddSubExtend.Sub.operands) x ?_ s ready step
          taken
  simp only [Forms.AddSubExtend.execSpec, Forms.AddSubExtend.execProg, BtiStep.bumps,
             Forms.AddSubExtend.footprint]
  scalar_certificate


theorem subs_btt {real : Type} [SailReal real] (x : Forms.AddSubExtend.Subs.Fields) (s : State)
    (ready : UserReady Forms.AddSubExtend.Subs.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.AddSubExtend.Subs.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.AddSubExtend.Subs.encode x)) s := by
  refine scalarProgram_btt Forms.AddSubExtend.Subs.decode_eq
      (Forms.AddSubExtend.exec_eq true true Forms.AddSubExtend.Subs.operands) x ?_ s ready step
          taken
  simp only [Forms.AddSubExtend.execSpec, Forms.AddSubExtend.execProg, BtiStep.bumps,
             Forms.AddSubExtend.footprint]
  scalar_certificate


theorem adr_btt {real : Type} [SailReal real] (x : Forms.AddressRelative.Adr.Fields) (s : State)
    (ready : UserReady Forms.AddressRelative.Adr.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3940] {s with regs := Register.SEE.set Forms.AddressRelative.Adr.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.AddressRelative.Adr.encode x)) s := by
  refine scalarProgram_btt Forms.AddressRelative.Adr.decode_eq
      (Forms.AddressRelative.exec_eq false Forms.AddressRelative.Adr.operands) x ?_ s ready step
          taken
  simp only [Forms.AddressRelative.execSpec, BtiStep.bumps]
  scalar_certificate


theorem adrp_btt {real : Type} [SailReal real] (x : Forms.AddressRelative.Adrp.Fields) (s : State)
    (ready : UserReady Forms.AddressRelative.Adrp.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3941] {s with regs := Register.SEE.set Forms.AddressRelative.Adrp.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.AddressRelative.Adrp.encode x)) s := by
  refine scalarProgram_btt Forms.AddressRelative.Adrp.decode_eq
      (Forms.AddressRelative.exec_eq true Forms.AddressRelative.Adrp.operands) x ?_ s ready step
          taken
  simp only [Forms.AddressRelative.execSpec, BtiStep.bumps]
  scalar_certificate


theorem ccmpImm_btt {real : Type} [SailReal real] (x : Forms.Conditional.CcmpImm.Fields) (s : State)
    (ready : UserReady Forms.Conditional.CcmpImm.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.CcmpImm.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Conditional.CcmpImm.encode x)) s := by
  refine scalarProgram_btt Forms.Conditional.CcmpImm.decode_eq
      (Forms.Conditional.exec_eq (.compareImm true) Forms.Conditional.CcmpImm.operands) x ?_ s ready
          step taken
  simp only [Forms.Conditional.execSpec, Forms.Conditional.execProg, Forms.Conditional.branchProg,
             Forms.Conditional.sampleProg, BtiStep.bumps, Forms.Conditional.footprint,
                 Forms.Conditional.sampleFootprint]
  scalar_certificate


theorem ccmpReg_btt {real : Type} [SailReal real] (x : Forms.Conditional.CcmpReg.Fields) (s : State)
    (ready : UserReady Forms.Conditional.CcmpReg.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.CcmpReg.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Conditional.CcmpReg.encode x)) s := by
  refine scalarProgram_btt Forms.Conditional.CcmpReg.decode_eq
      (Forms.Conditional.exec_eq (.compareReg true) Forms.Conditional.CcmpReg.operands) x ?_ s ready
          step taken
  simp only [Forms.Conditional.execSpec, Forms.Conditional.execProg, Forms.Conditional.branchProg,
             Forms.Conditional.sampleProg, BtiStep.bumps, Forms.Conditional.footprint,
                 Forms.Conditional.sampleFootprint]
  scalar_certificate


theorem csel_btt {real : Type} [SailReal real] (x : Forms.Conditional.Csel.Fields) (s : State)
    (ready : UserReady Forms.Conditional.Csel.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.Csel.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csel.encode x)) s := by
  refine scalarProgram_btt Forms.Conditional.Csel.decode_eq
      (Forms.Conditional.exec_eq (.select false false) Forms.Conditional.Csel.operands) x ?_ s ready
          step taken
  simp only [Forms.Conditional.execSpec, Forms.Conditional.execProg, Forms.Conditional.branchProg,
             Forms.Conditional.sampleProg, BtiStep.bumps, Forms.Conditional.footprint,
                 Forms.Conditional.sampleFootprint]
  scalar_certificate


theorem csinc_btt {real : Type} [SailReal real] (x : Forms.Conditional.Csinc.Fields) (s : State)
    (ready : UserReady Forms.Conditional.Csinc.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.Csinc.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csinc.encode x)) s := by
  refine scalarProgram_btt Forms.Conditional.Csinc.decode_eq
      (Forms.Conditional.exec_eq (.select true false) Forms.Conditional.Csinc.operands) x ?_ s ready
          step taken
  simp only [Forms.Conditional.execSpec, Forms.Conditional.execProg, Forms.Conditional.branchProg,
             Forms.Conditional.sampleProg, BtiStep.bumps, Forms.Conditional.footprint,
                 Forms.Conditional.sampleFootprint]
  scalar_certificate


theorem csinv_btt {real : Type} [SailReal real] (x : Forms.Conditional.Csinv.Fields) (s : State)
    (ready : UserReady Forms.Conditional.Csinv.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.Csinv.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csinv.encode x)) s := by
  refine scalarProgram_btt Forms.Conditional.Csinv.decode_eq
      (Forms.Conditional.exec_eq (.select false true) Forms.Conditional.Csinv.operands) x ?_ s ready
          step taken
  simp only [Forms.Conditional.execSpec, Forms.Conditional.execProg, Forms.Conditional.branchProg,
             Forms.Conditional.sampleProg, BtiStep.bumps, Forms.Conditional.footprint,
                 Forms.Conditional.sampleFootprint]
  scalar_certificate


theorem csneg_btt {real : Type} [SailReal real] (x : Forms.Conditional.Csneg.Fields) (s : State)
    (ready : UserReady Forms.Conditional.Csneg.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.Csneg.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Conditional.Csneg.encode x)) s := by
  refine scalarProgram_btt Forms.Conditional.Csneg.decode_eq
      (Forms.Conditional.exec_eq (.select true true) Forms.Conditional.Csneg.operands) x ?_ s ready
          step taken
  simp only [Forms.Conditional.execSpec, Forms.Conditional.execProg, Forms.Conditional.branchProg,
             Forms.Conditional.sampleProg, BtiStep.bumps, Forms.Conditional.footprint,
                 Forms.Conditional.sampleFootprint]
  scalar_certificate


theorem ccmnImm_btt {real : Type} [SailReal real] (x : Forms.Conditional.CcmnImm.Fields) (s : State)
    (ready : UserReady Forms.Conditional.CcmnImm.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Conditional.CcmnImm.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Conditional.CcmnImm.encode x)) s := by
  refine scalarProgram_btt Forms.Conditional.CcmnImm.decode_eq
      (Forms.Conditional.exec_eq (.compareImm false) Forms.Conditional.CcmnImm.operands) x ?_ s
          ready step taken
  simp only [Forms.Conditional.execSpec, Forms.Conditional.execProg, Forms.Conditional.branchProg,
             Forms.Conditional.sampleProg, BtiStep.bumps, Forms.Conditional.footprint,
                 Forms.Conditional.sampleFootprint]
  scalar_certificate


theorem extr_btt {real : Type} [SailReal real] (x : Forms.Extract.Extr.Fields) (s : State)
    (ready : UserReady Forms.Extract.Extr.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Extract.Extr.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Extract.Extr.encode x)) s := by
  refine scalarProgram_btt Forms.Extract.Extr.decode_eq
      (Forms.Extract.exec_eq Forms.Extract.Extr.operands) x ?_ s ready step taken
  simp only [Forms.Extract.execSpec, Forms.Extract.execProg, BtiStep.bumps]
  scalar_certificate


theorem clz_btt {real : Type} [SailReal real] (x : Forms.LeadingCount.Clz.Fields) (s : State)
    (ready : UserReady Forms.LeadingCount.Clz.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.LeadingCount.Clz.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.LeadingCount.Clz.encode x)) s := by
  refine scalarProgram_btt Forms.LeadingCount.Clz.decode_eq
      (Forms.LeadingCount.exec_eq false Forms.LeadingCount.Clz.operands) x ?_ s ready step taken
  simp only [Forms.LeadingCount.execSpec, BtiStep.bumps]
  scalar_certificate


theorem msub_btt {real : Type} [SailReal real] (x : Forms.Multiply.Msub.Fields) (s : State)
    (ready : UserReady Forms.Multiply.Msub.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Multiply.Msub.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Msub.encode x)) s := by
  refine scalarProgram_btt Forms.Multiply.Msub.decode_eq
      (Forms.Multiply.exec_eq Forms.Multiply.Msub.op Forms.Multiply.Msub.operands) x ?_ s ready step
          taken
  simp only [Forms.Multiply.execSpec, Forms.Multiply.execProg, BtiStep.bumps,
             Forms.Multiply.footprint]
  scalar_certificate


theorem smulh_btt {real : Type} [SailReal real] (x : Forms.Multiply.Smulh.Fields) (s : State)
    (ready : UserReady Forms.Multiply.Smulh.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Multiply.Smulh.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Smulh.encode x)) s := by
  refine scalarProgram_btt Forms.Multiply.Smulh.decode_eq
      (Forms.Multiply.exec_eq Forms.Multiply.Smulh.op Forms.Multiply.Smulh.operands) x ?_ s ready
          step taken
  simp only [Forms.Multiply.execSpec, Forms.Multiply.execProg, BtiStep.bumps,
             Forms.Multiply.footprint]
  scalar_certificate


theorem umulh_btt {real : Type} [SailReal real] (x : Forms.Multiply.Umulh.Fields) (s : State)
    (ready : UserReady Forms.Multiply.Umulh.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Multiply.Umulh.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Umulh.encode x)) s := by
  refine scalarProgram_btt Forms.Multiply.Umulh.decode_eq
      (Forms.Multiply.exec_eq Forms.Multiply.Umulh.op Forms.Multiply.Umulh.operands) x ?_ s ready
          step taken
  simp only [Forms.Multiply.execSpec, Forms.Multiply.execProg, BtiStep.bumps,
             Forms.Multiply.footprint]
  scalar_certificate


theorem smaddl_btt {real : Type} [SailReal real] (x : Forms.Multiply.Smaddl.Fields) (s : State)
    (ready : UserReady Forms.Multiply.Smaddl.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Multiply.Smaddl.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Multiply.Smaddl.encode x)) s := by
  refine scalarProgram_btt Forms.Multiply.Smaddl.decode_eq
      (Forms.Multiply.exec_eq Forms.Multiply.Smaddl.op Forms.Multiply.Smaddl.operands) x ?_ s ready
          step taken
  simp only [Forms.Multiply.execSpec, Forms.Multiply.execProg, BtiStep.bumps,
             Forms.Multiply.footprint]
  scalar_certificate


theorem umsubl_btt {real : Type} [SailReal real] (x : Forms.MultiplySubLong.Umsubl.Fields)
    (s : State)
    (ready : UserReady Forms.MultiplySubLong.Umsubl.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.MultiplySubLong.Umsubl.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.MultiplySubLong.Umsubl.encode x)) s := by
  refine scalarProgram_btt Forms.MultiplySubLong.Umsubl.decode_eq
      (Forms.MultiplySubLong.exec_eq true Forms.MultiplySubLong.Umsubl.operands) x ?_ s ready step
          taken
  simp only [Forms.MultiplySubLong.execSpec, BtiStep.bumps]
  scalar_certificate


theorem lslv_btt {real : Type} [SailReal real] (x : Forms.VariableShift.Lslv.Fields) (s : State)
    (ready : UserReady Forms.VariableShift.Lslv.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.VariableShift.Lslv.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Lslv.encode x)) s := by
  refine scalarProgram_btt Forms.VariableShift.Lslv.decode_eq
      (Forms.VariableShift.exec_eq .ShiftType_LSL Forms.VariableShift.Lslv.operands) x ?_ s ready
          step taken
  simp only [Forms.VariableShift.execSpec, BtiStep.bumps]
  scalar_certificate


theorem lsrv_btt {real : Type} [SailReal real] (x : Forms.VariableShift.Lsrv.Fields) (s : State)
    (ready : UserReady Forms.VariableShift.Lsrv.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.VariableShift.Lsrv.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Lsrv.encode x)) s := by
  refine scalarProgram_btt Forms.VariableShift.Lsrv.decode_eq
      (Forms.VariableShift.exec_eq .ShiftType_LSR Forms.VariableShift.Lsrv.operands) x ?_ s ready
          step taken
  simp only [Forms.VariableShift.execSpec, BtiStep.bumps]
  scalar_certificate


theorem asrv_btt {real : Type} [SailReal real] (x : Forms.VariableShift.Asrv.Fields) (s : State)
    (ready : UserReady Forms.VariableShift.Asrv.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.VariableShift.Asrv.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Asrv.encode x)) s := by
  refine scalarProgram_btt Forms.VariableShift.Asrv.decode_eq
      (Forms.VariableShift.exec_eq .ShiftType_ASR Forms.VariableShift.Asrv.operands) x ?_ s ready
          step taken
  simp only [Forms.VariableShift.execSpec, BtiStep.bumps]
  scalar_certificate


theorem rorv_btt {real : Type} [SailReal real] (x : Forms.VariableShift.Rorv.Fields) (s : State)
    (ready : UserReady Forms.VariableShift.Rorv.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.VariableShift.Rorv.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.VariableShift.Rorv.encode x)) s := by
  refine scalarProgram_btt Forms.VariableShift.Rorv.decode_eq
      (Forms.VariableShift.exec_eq .ShiftType_ROR Forms.VariableShift.Rorv.operands) x ?_ s ready
          step taken
  simp only [Forms.VariableShift.execSpec, BtiStep.bumps]
  scalar_certificate


private theorem divide_btt {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {operands : F → Forms.Divide.Operands} {unsigned : Bool}
    (dispatch : RealBtiStep.DecodeEq encode (fun real _ x => Forms.Divide.body real unsigned
                                             (operands x))
      form.seeIndex [])
    (x : F) (s : State) (ready : UserReady form s) (step : StepReady s)
    (taken : TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  let after := BtiStep.bumpsState [] {s with regs := Register.SEE.set form.seeIndex s.regs}
  have stable : after.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have el0 : after.regs.PSTATE.EL = 0#2 := by rw [stable]; exact ready.el0
  have branch : BttNotReset after.regs := by rw [stable]; exact step.btt
  have nrw : after.regs.PSTATE.nRW = 0#1 := by rw [stable]; exact ready.aarch64
  refine btt_of_decodedProgram (body := fun y => Forms.Divide.body real unsigned (operands y)) x s
      ready step
    (dispatch real x s.regs._PC.toNat s (BtiStep.ready_see form s ready)) taken ?_
  change A64EL0OK (Forms.Divide.body real unsigned (operands x) after) ∧
    NoSee (Forms.Divide.body real unsigned (operands x) after)
  let p := (((Forms.Divide.execSpec unsigned operands).forCarrier real).prog x)
  have out : Forms.Divide.body real unsigned (operands x) after = p.run after :=
    Forms.Divide.exec_eq unsigned operands real x after el0
  have check : DecoderProgram p := by
    simp only [p, RealBtiStep.ExecSpec.forCarrier, Forms.Divide.execSpec, GprResult.prog,
               BtiStep.bumps]
    scalar_certificate
  exact out.symm ▸ check.run after ⟨el0, branch⟩ nrw

theorem andImm_btt {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields) (s : State)
    (ready : UserReady Forms.LogicalImm.And.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3944, 3945, 3946] {s with regs := Register.SEE.set Forms.LogicalImm.And.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.LogicalImm.And.encode x)) s := by
  refine guardedScalarProgram_btt Forms.LogicalImm.And.decode_eq
      (Forms.LogicalImm.exec_eq .LogicalOp_AND false) x ?_ s ready step taken
  simp only [Forms.LogicalImm.execSpec, Forms.LogicalImm.execProg, BtiStep.bumps,
             Forms.LogicalImm.resultFootprint]
  scalar_certificate


theorem bfm_btt {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields) (s : State)
    (ready : UserReady Forms.Bitfield.Bfm.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3977, 3978, 3979, 3980] {s with regs := Register.SEE.set Forms.Bitfield.Bfm.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Bitfield.Bfm.encode x)) s := by
  refine guardedScalarProgram_btt Forms.Bitfield.Bfm.decode_eq (Forms.Bitfield.exec_eq false false)
      x ?_ s ready step taken
  simp only [Forms.Bitfield.execSpec, Forms.Bitfield.execProg, BtiStep.bumps,
             Forms.Bitfield.footprint]
  scalar_certificate


theorem ubfm_btt {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields) (s : State)
    (ready : UserReady Forms.Bitfield.Ubfm.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3985, 3986, 3987, 3988] {s with regs := Register.SEE.set Forms.Bitfield.Ubfm.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Bitfield.Ubfm.encode x)) s := by
  refine guardedScalarProgram_btt Forms.Bitfield.Ubfm.decode_eq (Forms.Bitfield.exec_eq false true)
      x ?_ s ready step taken
  simp only [Forms.Bitfield.execSpec, Forms.Bitfield.execProg, BtiStep.bumps,
             Forms.Bitfield.footprint]
  scalar_certificate


theorem andsImm_btt {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields) (s : State)
    (ready : UserReady Forms.LogicalImm.Ands.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3947, 3948, 3949] {s with regs := Register.SEE.set Forms.LogicalImm.Ands.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.LogicalImm.Ands.encode x)) s := by
  refine guardedScalarProgram_btt Forms.LogicalImm.Ands.decode_eq
      (Forms.LogicalImm.exec_eq .LogicalOp_AND true) x ?_ s ready step taken
  simp only [Forms.LogicalImm.execSpec, Forms.LogicalImm.execProg, BtiStep.bumps,
             Forms.LogicalImm.resultFootprint]
  scalar_certificate


theorem eorImm_btt {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields) (s : State)
    (ready : UserReady Forms.LogicalImm.Eor.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3950, 3951, 3952] {s with regs := Register.SEE.set Forms.LogicalImm.Eor.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.LogicalImm.Eor.encode x)) s := by
  refine guardedScalarProgram_btt Forms.LogicalImm.Eor.decode_eq
      (Forms.LogicalImm.exec_eq .LogicalOp_EOR false) x ?_ s ready step taken
  simp only [Forms.LogicalImm.execSpec, Forms.LogicalImm.execProg, BtiStep.bumps,
             Forms.LogicalImm.resultFootprint]
  scalar_certificate


theorem orrImm_btt {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields) (s : State)
    (ready : UserReady Forms.LogicalImm.Orr.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3953, 3954, 3955] {s with regs := Register.SEE.set Forms.LogicalImm.Orr.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.LogicalImm.Orr.encode x)) s := by
  refine guardedScalarProgram_btt Forms.LogicalImm.Orr.decode_eq
      (Forms.LogicalImm.exec_eq .LogicalOp_ORR false) x ?_ s ready step taken
  simp only [Forms.LogicalImm.execSpec, Forms.LogicalImm.execProg, BtiStep.bumps,
             Forms.LogicalImm.resultFootprint]
  scalar_certificate


theorem sbfm_btt {real : Type} [SailReal real] (x : Forms.MaskImmediate.Fields) (s : State)
    (ready : UserReady Forms.Bitfield.Sbfm.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [3981, 3982, 3983, 3984] {s with regs := Register.SEE.set Forms.Bitfield.Sbfm.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Bitfield.Sbfm.encode x)) s := by
  refine guardedScalarProgram_btt Forms.Bitfield.Sbfm.decode_eq (Forms.Bitfield.exec_eq true true) x
      ?_ s ready step taken
  simp only [Forms.Bitfield.execSpec, Forms.Bitfield.execProg, BtiStep.bumps,
             Forms.Bitfield.footprint]
  scalar_certificate


theorem sdiv_btt {real : Type} [SailReal real] (x : Forms.Divide.Sdiv.Fields) (s : State)
    (ready : UserReady Forms.Divide.Sdiv.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Divide.Sdiv.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Divide.Sdiv.encode x)) s :=
  divide_btt Forms.Divide.Sdiv.decode_eq x s ready step taken


theorem udiv_btt {real : Type} [SailReal real] (x : Forms.Divide.Udiv.Fields) (s : State)
    (ready : UserReady Forms.Divide.Udiv.form s) (step : StepReady s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.Divide.Udiv.form.seeIndex s.regs})) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Forms.Divide.Udiv.encode x)) s :=
  divide_btt Forms.Divide.Udiv.decode_eq x s ready step taken


end IsaWitness.Std.UserView.Decode
end
