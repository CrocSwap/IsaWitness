/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorResultNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ReadyBtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ReadyBtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLength
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdLengthQuery
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdLengthQuery.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdVectorStore
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdVectorStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnableModel.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorResult.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.RangeFold
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.RangeFold.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorHalves.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorLanes.Defs
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.SimdLength IsaWitness.Std.SimdReg IsaWitness.Std.VectorEnable
open IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000


open IsaWitness.Std.Forms.VectorLogical

theorem andVector_noME {real : Type} [SailReal real] (x : And.Fields) (s : State)
    (ready : UserReady And.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set And.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set And.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (And.encode x)) s :=
  decodedVector_noME (decodeSites := fun _ => []) And.decode_eq x s ready off
    (dataSize_legal (And.wide x))
        (maskModel_run .and false (And.wide x) (And.dst x) (And.srcN x) (And.srcM x)) access taken

theorem bicRegVector_noME {real : Type} [SailReal real] (x : BicReg.Fields) (s : State)
    (ready : UserReady BicReg.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set BicReg.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set BicReg.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (BicReg.encode x)) s :=
  decodedVector_noME (decodeSites := fun _ => []) BicReg.decode_eq x s ready off
    (dataSize_legal (BicReg.wide x))
        (maskModel_run .and true (BicReg.wide x) (BicReg.dst x) (BicReg.srcN x) (BicReg.srcM x))
            access taken

theorem orrRegVector_noME {real : Type} [SailReal real] (x : OrrReg.Fields) (s : State)
    (ready : UserReady OrrReg.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set OrrReg.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set OrrReg.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (OrrReg.encode x)) s :=
  decodedVector_noME (decodeSites := fun _ => []) OrrReg.decode_eq x s ready off
    (dataSize_legal (OrrReg.wide x))
        (maskModel_run .or false (OrrReg.wide x) (OrrReg.dst x) (OrrReg.srcN x) (OrrReg.srcM x))
            access taken

theorem bifVector_noME {real : Type} [SailReal real] (x : Bif.Fields) (s : State)
    (ready : UserReady Bif.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge (BtiStep.bumpsState [4000] {s with regs := Register.SEE.set Bif.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState [4000] {s with regs := Register.SEE.set Bif.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Bif.encode x)) s :=
  decodedVector_noME (decodeSites := fun _ => [4000]) Bif.decode_eq x s ready off
    (dataSize_legal (Bif.wide x))
        (bitModel_run .VBitOp_VBIF (Bif.wide x) (Bif.dst x) (Bif.srcN x) (Bif.srcM x)) access taken

theorem bitVector_noME {real : Type} [SailReal real] (x : Bit.Fields) (s : State)
    (ready : UserReady Bit.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge (BtiStep.bumpsState [4001] {s with regs := Register.SEE.set Bit.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState [4001] {s with regs := Register.SEE.set Bit.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Bit.encode x)) s :=
  decodedVector_noME (decodeSites := fun _ => [4001]) Bit.decode_eq x s ready off
    (dataSize_legal (Bit.wide x))
        (bitModel_run .VBitOp_VBIT (Bit.wide x) (Bit.dst x) (Bit.srcN x) (Bit.srcM x)) access taken

theorem bslVector_noME {real : Type} [SailReal real] (x : Bsl.Fields) (s : State)
    (ready : UserReady Bsl.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge (BtiStep.bumpsState [4002] {s with regs := Register.SEE.set Bsl.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState [4002] {s with regs := Register.SEE.set Bsl.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Bsl.encode x)) s :=
  decodedVector_noME (decodeSites := fun _ => [4002]) Bsl.decode_eq x s ready off
    (dataSize_legal (Bsl.wide x))
        (bitModel_run .VBitOp_VBSL (Bsl.wide x) (Bsl.dst x) (Bsl.srcN x) (Bsl.srcM x)) access taken

theorem eorVector_noME {real : Type} [SailReal real] (x : Eor.Fields) (s : State)
    (ready : UserReady Eor.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge (BtiStep.bumpsState [4003] {s with regs := Register.SEE.set Eor.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState [4003] {s with regs := Register.SEE.set Eor.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Eor.encode x)) s :=
  decodedVector_noME (decodeSites := fun _ => [4003]) Eor.decode_eq x s ready off
    (dataSize_legal (Eor.wide x))
        (bitModel_run .VBitOp_VEOR (Eor.wide x) (Eor.dst x) (Eor.srcN x) (Eor.srcM x)) access taken

theorem notVector_noME {real : Type} [SailReal real] (x : Not.Fields) (s : State)
    (ready : UserReady Not.form s) (off : Debug.Off s)
    (access : AdvSimdAccessEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Not.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState [] {s with regs := Register.SEE.set Not.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Not.encode x)) s :=
  decodedVector_noME (decodeSites := fun _ => []) Not.decode_eq x s ready off
    (dataSize_legal (Not.wide x)) (Not.model_run x) access taken


private theorem immediateVector_noME (dst : Fin 32) (op q : BitVec 1) (cmode : BitVec 4)
    (byte : BitVec 8)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (access : (Imm.selectOp cmode op q).isSome = true → AdvSimdAccessEdge s) :
    NoME (Imm.decodedBody dst op q cmode byte) s ∧
      NoSee (Imm.decodedBody dst op q cmode byte s) := by
  cases selected : Imm.selectOp cmode op q with
  | none =>
      have exactError : Imm.decodedBody dst op q cmode byte s = .error (.User (.Error_Undefined ()))
          s :=
        by
        simp only [Imm.decodedBody, selected]
        rfl
      refine ⟨noME_iff.2 ?_, by rw [exactError]; rfl⟩
      intro e t h
      rw [exactError] at h
      cases h
      exact ⟨_, rfl⟩
  | some kind =>
      have checked := vectorResult_noME (dataSize_legal (q == 1#1))
        (Imm.execute_run kind (q == 1#1) (expanded op cmode byte) dst) s cfg
            (access (by simp [selected]))
      simpa only [Imm.decodedBody, selected] using checked

theorem movi_noME {real : Type} [SailReal real] (x : Movi.Fields) (s : State)
    (ready : UserReady Movi.form s) (off : Debug.Off s)
    (access : (Movi.option x).isSome = true →
      AdvSimdAccessEdge
          (BtiStep.bumpsState (Movi.preSites x) {s with regs := Register.SEE.set Movi.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState (Movi.preSites x) {s with regs := Register.SEE.set Movi.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Movi.encode x)) s := by
  refine noME_a64_bti_at x s ready off (Movi.decode_eq real x s.regs._PC.toNat s ready)
    ?_ ((takenBtiEdge_iff _).1 taken)
  exact immediateVector_noME (Movi.dst x) (Movi.op x) x.q (Movi.cmode x) (Movi.byte x) _
    (ReadyBtiStep.preparedConfig ready _ _) access

theorem bicImmVector_noME {real : Type} [SailReal real] (x : BicImm.Fields) (s : State)
    (ready : UserReady BicImm.form s) (off : Debug.Off s)
    (access : (BicImm.option x).isSome = true →
      AdvSimdAccessEdge
          (BtiStep.bumpsState (BicImm.preSites x) {s with regs := Register.SEE.set BicImm.form.seeIndex s.regs}))
    (taken : TakenBtiEdge (BtiStep.bumpsState (BicImm.preSites x) {s with regs := Register.SEE.set BicImm.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (BicImm.encode x)) s := by
  refine noME_a64_bti_at x s ready off (BicImm.decode_eq real x s.regs._PC.toNat s ready)
    ?_ ((takenBtiEdge_iff _).1 taken)
  exact immediateVector_noME (BicImm.dst x) (BicImm.op x) x.q (BicImm.cmode x) (BicImm.byte x) _
    (ReadyBtiStep.preparedConfig ready _ _) access

end IsaWitness.Std.UserView.Decode
end
