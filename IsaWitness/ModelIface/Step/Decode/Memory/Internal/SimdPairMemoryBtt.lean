/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdPairExecuteBtt
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarRegisterOffsetBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarIndexedMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpPairNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpPairNoME

public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescASIMD
import IsaWitness.ModelIface.Step.Kit.Memory.Internal.AccDesc
public import IsaWitness.ModelIface.Step.Interface.Ready

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
public section
open IsaWitness.Std.UserView.Btt
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.Mem IsaWitness.Std.Forms.SimdFpPair
set_option autoImplicit false


namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
open IsaWitness.Std.UserView.Btt IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Exception
open IsaWitness.Std.Translate.Proof

theorem vectorPairSource (mode : VectorPairAddressing) (size : VectorPairSize) (op : MemOp)
    (rn : BitVec 5) (rt rt2 : Fin 32) (offset : BitVec 64) (unknown : Bool) :
    BttKeep (frozenVectorPair mode size op rn rt rt2 offset unknown) := by
  unfold frozenVectorPair
  cases mode.nonTemp
  · simp only [ Bool.false_eq_true, ↓reduceIte]
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_pair_simdfp_post_idx _ _ _ _ _ _ _ _ _ _ _
  · simp only [ ↓reduceIte]
    exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_pair_simdfp_no_alloc _ _ _ _ _ _ _ _ _ _ _

theorem vectorPairStoreDecode_btt {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit}
    (dispatch : BtiStep.DecodeEq encode model form.seeIndex []) (x : F) (s : State)
    (ready : UserReady form s) (step : StepReady s) (source : BttKeep (model x))
    (mode : VectorPairAddressing) (rn rt rt2 : BitVec 5) (imm : BitVec 7) (opc : BitVec 2)
    (programRun : ∀ t, MemStep.MemReady t →
      model x t = (vectorPairStoreProgram mode rn rt rt2 imm opc).run t)
    (bti : TakenBtiEdge (loadDecodeState form [] s)) (fp : FpAccessEdge (loadDecodeState form [] s))
    (stack : ∀ t, AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      LoadStackEntry rn (vectorPairBaseState mode t))
    (memory : ∀ size t address before, pairSize opc = some size →
      AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      SimdMemoryAddress rn (vectorPairBaseState mode t) address before →
      SimdPairStoreOutcomes size.transfer (pairRegister rt) (pairRegister rt2) (mode.accessAddress address (pairOffset size imm))
        (vectorPairAccess mode .MemOp_STORE rn t) before) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine btt_of_bti_source x s ready step (dispatch real x _ s (BtiStep.ready_see form s ready)) ?_ source bti
  dsimp only
  intro _
  suffices checked : NoME (model x) (loadDecodeState form [] s) ∧ NoSee (model x (loadDecodeState form [] s)) from checked.2
  let decoded := loadDecodeState form [] s
  refine outcomes_of_eq (programRun decoded (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))) ?_
  unfold vectorPairStoreProgram
  cases width : pairSize opc with
  | none => exact undefinedProgram_noME decoded
  | some size =>
    exact strVectorPair_noME mode size rn (pairRegister rt) (pairRegister rt2) _ decoded
      (ReadyBtiStep.preparedConfig ready _ _) fp stack
      (fun t a before enabled base => memory size t a before width enabled base)

end IsaWitness.Std.UserView.Decode
end
