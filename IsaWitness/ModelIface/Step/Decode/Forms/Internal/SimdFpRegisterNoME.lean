/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubExtend.Extend.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubImm.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.AddSubShift.Core.Lemmas
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.BtiEffects
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.BtiEffects.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFP.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDFPEffects.Defs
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.ScalarFP.EffectBounds
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.ScalarFP.EffectBounds.Defs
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
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.SimdFpRegister
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

/-- The exact state of the FP check after successful register-offset extension. -/
noncomputable def simdRegisterFpState (s : State) : State :=
  BtiStep.bumpsState Forms.AddSubExtend.extendSites s

theorem simdRegisterFpState_regs (s : State) : (simdRegisterFpState s).regs = s.regs :=
  BtiStep.bumpsState_regs _ _

def simdRegisterOffset (size : VectorTransferSize) (rm : BitVec 5) (optionBits : BitVec 3)
    (scaleBit : BitVec 1) (s : State) : BitVec 64 :=
  Forms.AddSubExtend.regValue (Forms.AddSubExtend.kind optionBits)
    (registerShift size (scaleBit == 1#1)) (rd64 rm s.regs)

/-- The actual register-offset payload after extension, FP enablement and base selection. -/
def registerSimdMemory (load : Bool) (size : VectorTransferSize) (rt : BitVec 5)
    (address : BitVec 64) (enabled before : State) : Prop :=
  let acc := simdMemoryAccess 4578 4579 (registerMemOp load) true enabled
  if load then
    (∃ value final, Mem_read address size.bytes acc before = .ok value final) ∨
      ∃ final, Mem_read address size.bytes acc before = .error (.User (.Error_ExceptionTaken ()))
          final
  else
    let action := Mem_set address size.bytes acc (SimdReg.readV (target rt) size.bits before.regs)
    (∃ final, action before = .ok () final) ∨
      ∃ final, action before = .error (.User (.Error_ExceptionTaken ())) final

theorem registerVector_decode_noME {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32}
    (load : Bool) (rn rm rt : BitVec 5) (options : BitVec 3) (scale : BitVec 1)
    (size : Option VectorTransferSize) (x : F) (s : State) (ready : UserReady form s)
        (off : Debug.Off s)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => registerModel load rn rm rt options scale
                                              size)
        (loadDecodeState form [] s))
    (fp : FpAccessEdge (simdRegisterFpState (loadDecodeState form [] s)))
    (bti : TakenBtiEdge (loadDecodeState form [] s))
    (stack : ∀ t, AArch64_CheckFPEnabled () (simdRegisterFpState (loadDecodeState form [] s)) = .ok () t →
      LoadStackEntry rn (simdMemoryBaseState 4578 4579 t))
    (memory : ∀ w t address before, size = some w → optionInvalid options = false →
      AArch64_CheckFPEnabled () (simdRegisterFpState (loadDecodeState form [] s)) = .ok () t →
      SimdMemoryAddress rn (simdMemoryBaseState 4578 4579 t) address before →
      registerSimdMemory load w rt
          (address + simdRegisterOffset w rm options scale (loadDecodeState form [] s)) t before) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine noME_a64_bti_at (body := fun _ => registerModel load rn rm rt options scale size)
      (sites := [])
    x s ready off dispatch ?_ ((takenBtiEdge_iff _).1 bti)
  let decoded := loadDecodeState form [] s
  refine outcomes_of_eq (registerProg_run load rn rm rt options scale size decoded
    (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))) ?_
  cases width : size with
  | none => exact undefinedProgram_noME decoded
  | some w =>
    cases valid : optionInvalid options
    · simp only [registerProg, valid, Bool.false_eq_true, ite_false]
      let offset := simdRegisterOffset w rm options scale decoded
      let t := simdRegisterFpState decoded
      have cfg : ReadyBtiStep.ExecutionConfig t.regs := by
        rw [simdRegisterFpState_regs]
        exact ReadyBtiStep.preparedConfig ready _ _
      let tail (acc : AccessDescriptor) (base : BitVec 64) :=
        if load then loadVector w (target rt) (base + offset) acc else storeVector w (target rt)
            (base + offset) acc
      have runEq : (registerVectorProg w load rn rm (target rt) (Forms.AddSubExtend.kind options)
          (scale == 1#1)).run decoded = (vectorImmediatePrefix 4578 4579 (registerMemOp load) rn
              true tail).run t := by
        simp only [registerVectorProg, Prog.run_peek, BtiStep.run_bumps, tail, offset,
                   simdRegisterOffset]
        rfl
      refine outcomes_of_eq runEq (fpCheckProgram_noME _ t cfg fp ?_)
      intro enabled on
      have payload (addr : BitVec 64) (before : State)
          (selected : SimdMemoryAddress rn (simdMemoryBaseState 4578 4579 enabled) addr before) :
          let p := tail (simdMemoryAccess 4578 4579 (registerMemOp load) true enabled) addr
          NoME p.run before ∧ NoSee (p.run before) := by
        have mem := memory w enabled addr before width valid on selected
        cases load
        · exact storeVector_noME _ _ _ _ _ mem
        · exact loadVector_noME _ _ _ _ _ mem
      apply simdMemoryBase_noME 4578 4579 _ rn true id tail enabled (stack enabled on)
      · intro sp good
        exact payload _ _ (.inl ⟨sp, good, rfl, rfl⟩)
      · intro gpr
        exact payload _ _ (.inr ⟨gpr, rfl, rfl⟩)
    · simp only [registerProg, valid, ite_true]
      exact undefinedProgram_noME decoded

end IsaWitness.Std.UserView.Decode

end
