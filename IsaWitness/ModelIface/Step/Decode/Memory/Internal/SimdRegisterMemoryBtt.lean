/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SimdFpRegisterNoME

public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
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
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.SimdFpRegisterNoME
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LdrNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamASIMD
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
import IsaWitness.ModelIface.Step.Kit.Memory.Internal.AccDesc
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open IsaWitness.Std.UserView.Btt
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Forms.SimdFpRegister
set_option autoImplicit false
namespace IsaWitness.Std.UserView.Btt
set_option maxHeartbeats 4000000
private theorem BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_register
    (datasize : Nat) (extend_type : ExtendType)
  (m : Nat) (memop : MemOp) (n : Nat) (nontemporal postindex : Bool) (shift t : Nat)
      (tagchecked wback : Bool) :
    BttKeep (_root_.ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_register datasize
             extend_type m memop n nontemporal postindex shift t tagchecked wback) :=
      by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_register
  btt_free



end IsaWitness.Std.UserView.Btt

namespace IsaWitness.Std.UserView.Decode
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem IsaWitness.Std.Mem.Store
    IsaWitness.Std.SimdAccess
open IsaWitness.Std.Exception IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Forms.SimdFpUnsigned (transferSize)

private theorem registerSource (load : Bool) (rn rm rt : BitVec 5) (options : BitVec 3)
    (scale : BitVec 1) (size : Option VectorTransferSize) :
    BttKeep (registerModel load rn rm rt options scale size) := by
  cases size with
  | none => exact of_frame _ (fun _ => rfl)
  | some width =>
    cases h : optionInvalid options
    · simpa only [registerModel, h, Bool.false_eq_true, ↓reduceIte] using
        BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_register
          width.bits (Forms.AddSubExtend.kind options) rm.toNat (registerMemOp load) rn.toNat false
              false
          (registerShift width (scale == 1#1)) (target rt).val true false
    · simp only [registerModel, h, ↓reduceIte]
      exact of_frame _ (fun _ => rfl)

theorem registerVector_decode_btt {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32}
    (load : Bool) (rn rm rt : BitVec 5) (options : BitVec 3) (scale : BitVec 1)
    (size : Option VectorTransferSize) (x : F) (s : State) (ready : UserReady form s)
        (step : StepReady s)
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
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine btt_of_bti_source (body := fun _ => registerModel load rn rm rt options scale size)
    (sites := []) x s ready step dispatch ?_ (registerSource load rn rm rt options scale size) bti
  dsimp only
  intro _
  suffices checked : NoME (registerModel load rn rm rt options scale size)
      (loadDecodeState form [] s) ∧
      NoSee (registerModel load rn rm rt options scale size (loadDecodeState form [] s)) from
          checked.2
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
