/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdHalves
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.StoreCross
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.LoadData
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdFpMemoryNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescASIMD
import IsaWitness.ModelIface.Step.Kit.Memory.Internal.AccDesc

import IsaWitness.ModelIface.Step.Decode.Memory.Internal.SimdSignedMemoryBtt
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Kit.Closure.UserOnly
open IsaWitness.Std.Exception IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.SimdFpUnsigned

namespace IsaWitness.Std.UserView.Decode
open IsaWitness.Std.UserView.Btt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem ldrVectorU_btt {real : Type} [SailReal real] (x : Ldr.Fields) (s : State)
    (ready : UserReady Ldr.form s) (step : StepReady s)
    (fp : FpAccessEdge
     (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ldr.form.seeIndex s.regs}))
    (bti : TakenBtiEdge
     (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ldr.form.seeIndex s.regs}))
    (stack : ∀ t, AArch64_CheckFPEnabled ()
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ldr.form.seeIndex s.regs}) = .ok () t
          →
      LoadStackEntry x.rn (simdMemoryBaseState 4460 4461 t))
    (payload : ∀ size t address before, transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled ()
        (BtiStep.bumpsState [] {s with regs := Register.SEE.set Ldr.form.seeIndex s.regs}) = .ok ()
            t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      let action := Mem_read (address + offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_LOAD (x.rn.toNat != 31) t)
      (∃ v final, action before = .ok v final) ∨
        ∃ final, action before = .error (.User (.Error_ExceptionTaken ())) final) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Ldr.encode x)) s := by
  have source : BttKeep (Ldr.model x) := by
    unfold Ldr.model Ldr.execute
    cases transferSize x.high x.size
    · exact of_frame _ (fun _ => rfl)
    · exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx
        _ _ _ _ _ _ _ _ _
  refine btt_of_bti_source x s ready step
    (Ldr.decode_eq real x _ s (BtiStep.ready_see Ldr.form s ready)) ?_ source bti
  dsimp only
  intro _
  let t := BtiStep.bumpsState [] {s with regs := Register.SEE.set Ldr.form.seeIndex s.regs}
  have readyAt : MemStep.MemReady t := MemStep.memReady_decode _ _ (MemStep.memReady_of ready)
  refine (outcomes_of_eq (Ldr.program_run x t readyAt) ?_).2
  unfold Ldr.program
  split
  · exact undefinedProgram_noME t
  · rename_i size hsize
    unfold ldrVectorUProg
    refine simdUnsignedPrefix_noME _ _ _ t (ReadyBtiStep.preparedConfig ready _ _) fp stack ?_
    intro enabledState addr before enabled base
    exact loadVector_noME _ _ _ _ _ (payload size enabledState addr before hsize enabled base)

theorem strVectorU_btt {real : Type} [SailReal real] (x : Str.Fields) (s : State)
    (ready : UserReady Str.form s) (step : StepReady s)
    (fp : FpAccessEdge
     (BtiStep.bumpsState [] {s with regs := Register.SEE.set Str.form.seeIndex s.regs}))
    (bti : TakenBtiEdge
     (BtiStep.bumpsState [] {s with regs := Register.SEE.set Str.form.seeIndex s.regs}))
    (stack : ∀ t, AArch64_CheckFPEnabled ()
      (BtiStep.bumpsState [] {s with regs := Register.SEE.set Str.form.seeIndex s.regs}) = .ok () t
          →
      LoadStackEntry x.rn (simdMemoryBaseState 4460 4461 t))
    (payload : ∀ size t address before, transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled ()
        (BtiStep.bumpsState [] {s with regs := Register.SEE.set Str.form.seeIndex s.regs}) = .ok ()
            t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      let action := Mem_set (address + offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_STORE (x.rn.toNat != 31) t)
        (SimdReg.readV (Str.target x.rt) size.bits before.regs)
      (∃ final, action before = .ok () final) ∨
        ∃ final, action before = .error (.User (.Error_ExceptionTaken ())) final) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Str.encode x)) s := by
  have source : BttKeep (Str.model x) := by
    unfold Str.model Str.execute
    cases transferSize x.high x.size
    · exact of_frame _ (fun _ => rfl)
    · exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx
        _ _ _ _ _ _ _ _ _
  refine btt_of_bti_source x s ready step
    (Str.decode_eq real x _ s (BtiStep.ready_see Str.form s ready)) ?_ source bti
  dsimp only
  intro _
  let t := BtiStep.bumpsState [] {s with regs := Register.SEE.set Str.form.seeIndex s.regs}
  have readyAt : MemStep.MemReady t := MemStep.memReady_decode _ _ (MemStep.memReady_of ready)
  refine (outcomes_of_eq (Str.program_run x t readyAt) ?_).2
  unfold Str.program
  split
  · exact undefinedProgram_noME t
  · rename_i size hsize
    unfold strVectorUProg
    refine simdUnsignedPrefix_noME _ _ _ t (ReadyBtiStep.preparedConfig ready _ _) fp stack ?_
    intro enabledState addr before enabled base
    exact storeVector_noME _ _ _ _ _ (payload size enabledState addr before hsize enabled base)

end IsaWitness.Std.UserView.Decode
end
