/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdSingleMemoryBttCatalogue
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BranchDecodeNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SimdFpSignedNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SimdFpRegisterNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME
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

variable {context : State → Prop}
    {signedBacking : Form → State → VectorImmediateMode → Bool → BitVec 5 → BitVec 64 → Option VectorTransferSize → Prop}
    {registerBacking : Form → State → Bool → BitVec 5 → BitVec 5 → BitVec 3 → BitVec 1 → Option VectorTransferSize → Prop}
    {readBacking storeBacking : State → BitVec 64 → Nat → AccessDescriptor → Prop}

open Forms.SimdFpImmediate in
private theorem signedVector_branch_noME {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32}
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking
     storeBacking)
    (mode : VectorImmediateMode) (load : Bool) (rn rt : BitVec 5) (imm : BitVec 9)
    (size : Option VectorTransferSize) (x : F) (s : State) (ready : UserReady form s)
        (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (configured : context s)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => immediateModel mode load rt rn imm size)
        (loadDecodeState form [] s))
    (backing : signedBacking form s mode load rn (sign_extend imm 64) size) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  signedVector_decode_noME mode load rn rt imm size x s ready off dispatch
    (execution.fp [] s ready off encoding configured)
    (execution.bti [] s ready off encoding configured)
    (execution.signedStack s mode rn ready off encoding configured)
    (execution.signedMemory mode load rn rt (sign_extend imm 64) size s ready off encoding
     configured backing)

open Forms.SimdFpRegister in
private theorem registerVector_branch_noME {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32}
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking
     storeBacking)
    (load : Bool) (rn rm rt : BitVec 5) (options : BitVec 3) (scale : BitVec 1)
    (size : Option VectorTransferSize) (x : F) (s : State) (ready : UserReady form s)
        (off : Debug.Off s)
    (encoding : ThisInstrA64 s.regs) (configured : context s)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => registerModel load rn rm rt options scale
                                              size)
        (loadDecodeState form [] s))
    (backing : registerBacking form s load rn rm options scale size) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s :=
  registerVector_decode_noME load rn rm rt options scale size x s ready off dispatch
    (execution.fp Forms.AddSubExtend.extendSites s ready off encoding configured)
    (execution.bti [] s ready off encoding configured)
    (execution.registerStack s rn ready off encoding configured)
    (execution.registerMemory load rn rm rt options scale size s ready off encoding configured
     backing)

/-- The single-register SIMD memory rows reuse the exact FP, SP and data-memory outcomes. -/
theorem simdSingleMemoryForms_noModelError
    (execution : SimdSingleMemoryBranchScope context signedBacking registerBacking readBacking
     storeBacking) :
    ∀ row ∈ simdSingleMemoryBranchForms execution, row.NoModelError := by
  unfold simdSingleMemoryBranchForms
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact registerVector_branch_noME (real := real) execution true x.rn x.rm x.rt x.optionBits
        x.scaleBit _ x s ready off latch cfg
      (Forms.SimdFpRegister.Ldr.decode_eq real x _ s
       (BtiStep.ready_see Forms.SimdFpRegister.Ldr.form s ready)) backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact registerVector_branch_noME (real := real) execution false x.rn x.rm x.rt x.optionBits
        x.scaleBit _ x s ready off latch cfg
      (Forms.SimdFpRegister.Str.decode_eq real x _ s
       (BtiStep.ready_see Forms.SimdFpRegister.Str.form s ready)) backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact ldrVectorU_noME (real := real) x s ready off
        (execution.fp [] s ready off latch cfg)
        (execution.bti [] s ready off latch cfg)
        (execution.unsignedStack s x.rn ready off latch cfg)
        (execution.readMemory x s ready off latch cfg backing)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact strVectorU_noME (real := real) x s ready off
        (execution.fp [] s ready off latch cfg)
        (execution.bti [] s ready off latch cfg)
        (execution.unsignedStack s x.rn ready off latch cfg)
        (execution.storeMemory x s ready off latch cfg backing)) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact signedVector_branch_noME (real := real) execution .postIndexed true x.rn x.rt x.imm _ x s
        ready off latch cfg
      (Forms.SimdFpImmediate.LdrPost.decode_eq real x _ s
       (BtiStep.ready_see Forms.SimdFpImmediate.LdrPost.form s ready)) backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact signedVector_branch_noME (real := real) execution .preIndexed true x.rn x.rt x.imm _ x s
        ready off latch cfg
      (Forms.SimdFpImmediate.LdrPre.decode_eq real x _ s
       (BtiStep.ready_see Forms.SimdFpImmediate.LdrPre.form s ready)) backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact signedVector_branch_noME (real := real) execution .postIndexed false x.rn x.rt x.imm _ x s
        ready off latch cfg
      (Forms.SimdFpImmediate.StrPost.decode_eq real x _ s
       (BtiStep.ready_see Forms.SimdFpImmediate.StrPost.form s ready)) backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact signedVector_branch_noME (real := real) execution .preIndexed false x.rn x.rt x.imm _ x s
        ready off latch cfg
      (Forms.SimdFpImmediate.StrPre.decode_eq real x _ s
       (BtiStep.ready_see Forms.SimdFpImmediate.StrPre.form s ready)) backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact signedVector_branch_noME (real := real) execution .unscaled true x.rn x.rt x.imm _ x s
        ready off latch cfg
      (Forms.SimdFpImmediate.Ldur.decode_eq real x _ s
       (BtiStep.ready_see Forms.SimdFpImmediate.Ldur.form s ready)) backing) ?_
  refine decodeRows_noME_cons (by
    intro real _ _ x s ready off latch cfg backing
    exact signedVector_branch_noME (real := real) execution .unscaled false x.rn x.rt x.imm _ x s
        ready off latch cfg
      (Forms.SimdFpImmediate.Stur.decode_eq real x _ s
       (BtiStep.ready_see Forms.SimdFpImmediate.Stur.form s ready)) backing) ?_
  intro row present
  exact (List.not_mem_nil present).elim

end IsaWitness.Std.UserView.Decode
end
