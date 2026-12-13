/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Defs.FpBttCatalogue
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdSignedMemoryBtt
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdRegisterMemoryBtt
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdUnsignedMemoryBtt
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.GPR
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.PairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPair.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPPairStore.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Sequence
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Sequence
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.GcsPush
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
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
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnable
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnable.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorEnableModel
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorEnableModel.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPEffects.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ScalarFP.EffectBounds
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ScalarFP.EffectBounds.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorResult
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.VectorResult.Defs
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SimdFpRegisterNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SimdAccess IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.SimdFpUnsigned (transferSize)
open IsaWitness.Std.Forms.SimdFpRegister (optionInvalid)
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000

structure SimdSingleMemoryBranchScope (context : State → Prop)
    (signedBacking : Form → State → VectorImmediateMode → Bool → BitVec 5 → BitVec 64 → Option
     VectorTransferSize → Prop)
    (registerBacking : Form → State → Bool → BitVec 5 → BitVec 5 → BitVec 3 → BitVec 1 → Option
     VectorTransferSize → Prop)
    (readBacking storeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop) : Prop where
  bti : BranchBtiScope context
  fp : BranchFpAccessScope context
  signedStack : ∀ {form : Form} (s : State) (mode : VectorImmediateMode) (rn : BitVec 5),
    UserReady form s → Debug.Off s → ThisInstrA64 s.regs → context s →
    ∀ t, AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      LoadStackEntry rn (simdMemoryBaseState mode.first mode.second t)
  registerStack : ∀ {form : Form} (s : State) (rn : BitVec 5),
    UserReady form s → Debug.Off s → ThisInstrA64 s.regs → context s →
    ∀ t, AArch64_CheckFPEnabled () (simdRegisterFpState (loadDecodeState form [] s)) = .ok () t →
      LoadStackEntry rn (simdMemoryBaseState 4578 4579 t)
  unsignedStack : ∀ {form : Form} (s : State) (rn : BitVec 5),
    UserReady form s → Debug.Off s → ThisInstrA64 s.regs → context s →
    ∀ t, AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      LoadStackEntry rn (simdMemoryBaseState 4460 4461 t)
  signedMemory : ∀ {form : Form}
    (mode : VectorImmediateMode) (load : Bool) (rn rt : BitVec 5) (offset : BitVec 64)
    (size : Option VectorTransferSize) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (backing : signedBacking form s mode load rn offset size),
    ∀ w t address before, size = some w →
      AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      SimdMemoryAddress rn (simdMemoryBaseState mode.first mode.second t) address before →
      signedSimdMemory mode load w rn rt offset address t before
  registerMemory : ∀ {form : Form}
    (load : Bool) (rn rm rt : BitVec 5) (options : BitVec 3) (scale : BitVec 1)
    (size : Option VectorTransferSize) (s : State) (ready : UserReady form s) (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (matched : context s)
    (backing : registerBacking form s load rn rm options scale size),
    ∀ w t address before, size = some w → optionInvalid options = false →
      AArch64_CheckFPEnabled () (simdRegisterFpState (loadDecodeState form [] s)) = .ok () t →
      SimdMemoryAddress rn (simdMemoryBaseState 4578 4579 t) address before →
      registerSimdMemory load w rt
          (address + simdRegisterOffset w rm options scale (loadDecodeState form [] s)) t before
  readMemory : ∀ (x : Forms.SimdFpUnsigned.Ldr.Fields) (s : State)
    (ready : UserReady Forms.SimdFpUnsigned.Ldr.form s) (off : Debug.Off s)
        (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : ∀ size t address before, Forms.SimdFpUnsigned.transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState Forms.SimdFpUnsigned.Ldr.form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      readBacking before (address + Forms.SimdFpUnsigned.offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_LOAD (x.rn.toNat != 31) t)),
    ∀ size t address before, Forms.SimdFpUnsigned.transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled ()
        (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.SimdFpUnsigned.Ldr.form.seeIndex s.regs}) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      let action := Mem_read (address + Forms.SimdFpUnsigned.offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_LOAD (x.rn.toNat != 31) t)
      (∃ v final, action before = .ok v final) ∨
        ∃ final, action before = .error (.User (.Error_ExceptionTaken ())) final
  storeMemory : ∀ (x : Forms.SimdFpUnsigned.Str.Fields) (s : State)
    (ready : UserReady Forms.SimdFpUnsigned.Str.form s) (off : Debug.Off s)
        (encoding : ThisInstrA64 s.regs)
    (matched : context s)
    (backing : ∀ size t address before, Forms.SimdFpUnsigned.transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState Forms.SimdFpUnsigned.Str.form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      storeBacking before (address + Forms.SimdFpUnsigned.offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_STORE (x.rn.toNat != 31) t)),
    ∀ size t address before, Forms.SimdFpUnsigned.transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled ()
        (BtiStep.bumpsState [] {s with regs := Register.SEE.set Forms.SimdFpUnsigned.Str.form.seeIndex s.regs}) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      let action := Mem_set (address + Forms.SimdFpUnsigned.offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_STORE (x.rn.toNat != 31) t)
        (SimdReg.readV (Forms.SimdFpUnsigned.Str.target x.rt) size.bits before.regs)
      (∃ final, action before = .ok () final) ∨
        ∃ final, action before = .error (.User (.Error_ExceptionTaken ())) final

variable {context : State → Prop}
    {signedBacking : Form → State → VectorImmediateMode → Bool → BitVec 5 → BitVec 64 → Option VectorTransferSize → Prop}
    {registerBacking : Form → State → Bool → BitVec 5 → BitVec 5 → BitVec 3 → BitVec 1 → Option VectorTransferSize → Prop}
    {readBacking storeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}

open Forms.SimdFpImmediate in
private theorem signedVector_branch_btt {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32}
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking
     storeBacking)
    (mode : VectorImmediateMode) (load : Bool) (rn rt : BitVec 5) (imm : BitVec 9)
    (size : Option VectorTransferSize) (x : F) (s : State) (ready : UserReady form s)
        (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (configured : context s)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => immediateModel mode load rt rn imm size)
        (loadDecodeState form [] s))
    (backing : signedBacking form s mode load rn (sign_extend imm 64) size) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  signedVector_decode_btt mode load rn rt imm size x s ready step dispatch
    (execution.fp [] s ready step.off encoding configured)
    (execution.bti [] s ready step.off encoding configured)
    (execution.signedStack s mode rn ready step.off encoding configured)
    (execution.signedMemory mode load rn rt (sign_extend imm 64) size s ready step.off encoding
     configured backing)

open Forms.SimdFpImmediate Forms.SimdFpImmediate.LdrPost in
theorem ldrPostVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : signedBacking form s .postIndexed true x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  signedVector_branch_btt execution .postIndexed true x.rn x.rt x.imm _ x s ready step encoding
      configured
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing

open Forms.SimdFpImmediate Forms.SimdFpImmediate.LdrPre in
theorem ldrPreVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : signedBacking form s .preIndexed true x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  signedVector_branch_btt execution .preIndexed true x.rn x.rt x.imm _ x s ready step encoding
      configured
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing

open Forms.SimdFpImmediate Forms.SimdFpImmediate.StrPost in
theorem strPostVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : signedBacking form s .postIndexed false x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  signedVector_branch_btt execution .postIndexed false x.rn x.rt x.imm _ x s ready step encoding
      configured
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing

open Forms.SimdFpImmediate Forms.SimdFpImmediate.StrPre in
theorem strPreVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : signedBacking form s .preIndexed false x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  signedVector_branch_btt execution .preIndexed false x.rn x.rt x.imm _ x s ready step encoding
      configured
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing

open Forms.SimdFpImmediate Forms.SimdFpImmediate.Ldur in
theorem ldurVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : signedBacking form s .unscaled true x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  signedVector_branch_btt execution .unscaled true x.rn x.rt x.imm _ x s ready step encoding
      configured
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing

open Forms.SimdFpImmediate Forms.SimdFpImmediate.Stur in
theorem sturVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : signedBacking form s .unscaled false x.rn (sign_extend x.imm 64)
      (transferSize x.high x.size)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  signedVector_branch_btt execution .unscaled false x.rn x.rt x.imm _ x s ready step encoding
      configured
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing

open Forms.SimdFpRegister in
private theorem registerVector_branch_btt {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32}
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking
     storeBacking)
    (load : Bool) (rn rm rt : BitVec 5) (options : BitVec 3) (scale : BitVec 1)
    (size : Option VectorTransferSize) (x : F) (s : State) (ready : UserReady form s)
        (step : StepReady s)
    (encoding : ThisInstrA64 s.regs) (configured : context s)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => registerModel load rn rm rt options scale
                                              size)
        (loadDecodeState form [] s))
    (backing : registerBacking form s load rn rm options scale size) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  registerVector_decode_btt load rn rm rt options scale size x s ready step dispatch
    (execution.fp Forms.AddSubExtend.extendSites s ready step.off encoding configured)
    (execution.bti [] s ready step.off encoding configured)
    (execution.registerStack s rn ready step.off encoding configured)
    (execution.registerMemory load rn rm rt options scale size s ready step.off encoding configured
     backing)

open Forms.SimdFpRegister Forms.SimdFpRegister.Ldr in
theorem ldrRegVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : registerBacking form s true x.rn x.rm x.optionBits x.scaleBit
      (transferSize x.high x.size)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  registerVector_branch_btt execution true x.rn x.rm x.rt x.optionBits x.scaleBit _ x s ready step
      encoding configured
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing

open Forms.SimdFpRegister Forms.SimdFpRegister.Str in
theorem strRegVector_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking storeBacking)
    (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : registerBacking form s false x.rn x.rm x.optionBits x.scaleBit
      (transferSize x.high x.size)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  registerVector_branch_btt execution false x.rn x.rm x.rt x.optionBits x.scaleBit _ x s ready step
      encoding configured
    (decode_eq real x _ s (BtiStep.ready_see form s ready)) backing

open Forms.SimdFpUnsigned in
theorem ldrVectorU_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking
     storeBacking) (x : Ldr.Fields) (s : State)
    (ready : UserReady Ldr.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : ∀ size t address before, transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState Ldr.form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      readBacking before (address + offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_LOAD (x.rn.toNat != 31) t)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Ldr.encode x)) s :=
  ldrVectorU_btt x s ready step (execution.fp [] s ready step.off encoding configured)
    (execution.bti [] s ready step.off encoding configured)
    (execution.unsignedStack s x.rn ready step.off encoding configured)
    (execution.readMemory x s ready step.off encoding configured backing)

open Forms.SimdFpUnsigned in
theorem strVectorU_branch_btt {real : Type} [SailReal real]
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking
     storeBacking) (x : Str.Fields) (s : State)
    (ready : UserReady Str.form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (configured : context s)
    (backing : ∀ size t address before, transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState Str.form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      storeBacking before (address + offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_STORE (x.rn.toNat != 31) t)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Str.encode x)) s :=
  strVectorU_btt x s ready step (execution.fp [] s ready step.off encoding configured)
    (execution.bti [] s ready step.off encoding configured)
    (execution.unsignedStack s x.rn ready step.off encoding configured)
    (execution.storeMemory x s ready step.off encoding configured backing)

/-- Selected SIMD/FP single-register memory forms with exact access and memory outcomes. -/
@[expose] def simdSingleMemoryBranchForms
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking
     storeBacking) :
    List (BranchDecodeForm context) := [
  scopedBranchForm Forms.SimdFpRegister.Ldr.form Forms.SimdFpRegister.Ldr.encode
    (fun x s => registerBacking Forms.SimdFpRegister.Ldr.form s true x.rn x.rm x.optionBits x.scaleBit
      (Forms.SimdFpUnsigned.transferSize x.high x.size))
    (fun real _ x s ready step latch cfg backing => ldrRegVector_branch_btt (real := real)
     execution x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpRegister.Str.form Forms.SimdFpRegister.Str.encode
    (fun x s => registerBacking Forms.SimdFpRegister.Str.form s false x.rn x.rm x.optionBits x.scaleBit
      (Forms.SimdFpUnsigned.transferSize x.high x.size))
    (fun real _ x s ready step latch cfg backing => strRegVector_branch_btt (real := real)
     execution x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpUnsigned.Ldr.form Forms.SimdFpUnsigned.Ldr.encode
    (fun x s => ∀ size t address before, Forms.SimdFpUnsigned.transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState Forms.SimdFpUnsigned.Ldr.form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      readBacking before (address + Forms.SimdFpUnsigned.offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_LOAD (x.rn.toNat != 31) t))
    (fun real _ x s ready step latch cfg backing => ldrVectorU_branch_btt (real := real) execution
     x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpUnsigned.Str.form Forms.SimdFpUnsigned.Str.encode
    (fun x s => ∀ size t address before, Forms.SimdFpUnsigned.transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState Forms.SimdFpUnsigned.Str.form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      storeBacking before (address + Forms.SimdFpUnsigned.offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_STORE (x.rn.toNat != 31) t))
    (fun real _ x s ready step latch cfg backing => strVectorU_branch_btt (real := real) execution
     x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpImmediate.LdrPost.form Forms.SimdFpImmediate.LdrPost.encode
    (fun x s => signedBacking Forms.SimdFpImmediate.LdrPost.form s .postIndexed true x.rn
      (sign_extend x.imm 64) (Forms.SimdFpUnsigned.transferSize x.high x.size))
    (fun real _ x s ready step latch cfg backing => ldrPostVector_branch_btt (real := real)
     execution x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpImmediate.LdrPre.form Forms.SimdFpImmediate.LdrPre.encode
    (fun x s => signedBacking Forms.SimdFpImmediate.LdrPre.form s .preIndexed true x.rn
      (sign_extend x.imm 64) (Forms.SimdFpUnsigned.transferSize x.high x.size))
    (fun real _ x s ready step latch cfg backing => ldrPreVector_branch_btt (real := real)
     execution x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpImmediate.StrPost.form Forms.SimdFpImmediate.StrPost.encode
    (fun x s => signedBacking Forms.SimdFpImmediate.StrPost.form s .postIndexed false x.rn
      (sign_extend x.imm 64) (Forms.SimdFpUnsigned.transferSize x.high x.size))
    (fun real _ x s ready step latch cfg backing => strPostVector_branch_btt (real := real)
     execution x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpImmediate.StrPre.form Forms.SimdFpImmediate.StrPre.encode
    (fun x s => signedBacking Forms.SimdFpImmediate.StrPre.form s .preIndexed false x.rn
      (sign_extend x.imm 64) (Forms.SimdFpUnsigned.transferSize x.high x.size))
    (fun real _ x s ready step latch cfg backing => strPreVector_branch_btt (real := real)
     execution x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpImmediate.Ldur.form Forms.SimdFpImmediate.Ldur.encode
    (fun x s => signedBacking Forms.SimdFpImmediate.Ldur.form s .unscaled true x.rn
      (sign_extend x.imm 64) (Forms.SimdFpUnsigned.transferSize x.high x.size))
    (fun real _ x s ready step latch cfg backing => ldurVector_branch_btt (real := real) execution
     x s ready step latch cfg backing),
  scopedBranchForm Forms.SimdFpImmediate.Stur.form Forms.SimdFpImmediate.Stur.encode
    (fun x s => signedBacking Forms.SimdFpImmediate.Stur.form s .unscaled false x.rn
      (sign_extend x.imm 64) (Forms.SimdFpUnsigned.transferSize x.high x.size))
    (fun real _ x s ready step latch cfg backing => sturVector_branch_btt (real := real) execution
     x s ready step latch cfg backing)
]

end IsaWitness.Std.UserView.Decode
end
