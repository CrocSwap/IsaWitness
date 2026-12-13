/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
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
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SimdFpSignedNoME

import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SimdFpSignedNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME
import IsaWitness.ModelIface.Step.Kit.Memory.Internal.AccDesc
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open IsaWitness.Std.UserView.Btt
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Forms.SimdFpImmediate
open IsaWitness.Std.Forms.SimdFpUnsigned (transferSize)
set_option autoImplicit false
namespace IsaWitness.Std.UserView.Btt
set_option maxHeartbeats 4000000 in
theorem
    BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx
    (datasize : Nat) (memop : MemOp)
  (n : Nat) (nontemporal : Bool) (offset : BitVec 64) (postindex : Bool) (t : Nat)
      (tagchecked wback : Bool) :
    BttKeep (_root_.ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx datasize memop n nontemporal offset postindex t tagchecked wback) :=
      by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx
  btt_free



set_option maxHeartbeats 4000000 in
private theorem signedVectorUnscaledSource
    (dsz : Nat) (op : MemOp) (rn : Nat) (nontemporal : Bool) (offset : BitVec 64)
    (postIndex : Bool) (rt : Nat) (tagchecked wback : Bool) :
    BttKeep (execute_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal
      dsz op rn nontemporal offset postIndex rt tagchecked wback) := by
  unfold execute_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_normal
  btt_free

end IsaWitness.Std.UserView.Btt

namespace IsaWitness.Std.UserView.Decode
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Exception
    IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView.Decode

open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Exception
    IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView.Decode IsaWitness.Std.SimdAccess

private theorem immediateSource (mode : VectorImmediateMode) (load : Bool) (rt rn : BitVec 5)
    (imm : BitVec 9) (size : Option VectorTransferSize) :
    BttKeep (immediateModel mode load rt rn imm size) := by
  cases size with
  | none => exact of_frame _ (fun _ => rfl)
  | some width =>
    cases mode with
    | unscaled => exact signedVectorUnscaledSource _ _ _ _ _ _ _ _ _
    | preIndexed => exact
        BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx _ _ _ _ _ _ _ _ _
    | postIndexed => exact
        BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx _ _ _ _ _ _ _ _ _

theorem signedVector_decode_btt {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32}
    (mode : VectorImmediateMode) (load : Bool) (rn rt : BitVec 5) (imm : BitVec 9)
    (size : Option VectorTransferSize) (x : F) (s : State) (ready : UserReady form s)
        (step : StepReady s)
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat (encode x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => immediateModel mode load rt rn imm size)
        (loadDecodeState form [] s))
    (fp : FpAccessEdge (loadDecodeState form [] s)) (bti : TakenBtiEdge (loadDecodeState form [] s))
    (stack : ∀ t, AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      LoadStackEntry rn (simdMemoryBaseState mode.first mode.second t))
    (memory : ∀ w t address before, size = some w →
      AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      SimdMemoryAddress rn (simdMemoryBaseState mode.first mode.second t) address before →
      signedSimdMemory mode load w rn rt (sign_extend imm 64) address t before) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine btt_of_bti_source (body := fun _ => immediateModel mode load rt rn imm size)
    (sites := []) x s ready step dispatch ?_ (immediateSource mode load rt rn imm size) bti
  dsimp only
  intro _
  suffices checked : NoME (immediateModel mode load rt rn imm size) (loadDecodeState form [] s) ∧
      NoSee (immediateModel mode load rt rn imm size (loadDecodeState form [] s)) from checked.2
  let decoded := loadDecodeState form [] s
  refine outcomes_of_eq (immediate_run mode load rt rn imm size decoded
    (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))) ?_
  cases hw : size with
  | none => exact undefinedProgram_noME decoded
  | some w =>
    simp only [immediateProg]
    unfold signedVectorProg vectorImmediatePrefix
    apply fpCheckProgram_noME _ decoded (ReadyBtiStep.preparedConfig ready _ _) fp
    intro t enabled
    have payload (addr : BitVec 64) (before : State)
        (selected : SimdMemoryAddress rn (simdMemoryBaseState mode.first mode.second t) addr before)
            :
        let acc := simdMemoryAccess mode.first mode.second
          (if load then .MemOp_LOAD else .MemOp_STORE) (mode.tag rn) t
        let transfer := mode.addressing.accessAddress addr (sign_extend imm 64)
        let tail := vectorPairExit mode.addressing rn (addr + sign_extend imm 64)
        let p := if load then loadVectorThen w (target rt) transfer acc tail
          else storeVectorThen w (target rt) transfer acc tail
        NoME p.run before ∧ NoSee (p.run before) := by
      have mem := memory w t addr before hw enabled selected
      cases load
      · exact signedVectorStore_noME _ _ _ _ _ _ (vectorPairExit_returns _ _ _) mem
      · exact signedVectorLoad_noME _ _ _ _ _ _ (vectorPairExit_returns _ _ _) mem
    apply simdMemoryBase_noME mode.first mode.second _ rn _ id _ t (stack t enabled)
    · intro sp good
      exact payload _ _ (.inl ⟨sp, good, rfl, rfl⟩)
    · intro gpr
      exact payload _ _ (.inr ⟨gpr, rfl, rfl⟩)

end IsaWitness.Std.UserView.Decode
end
