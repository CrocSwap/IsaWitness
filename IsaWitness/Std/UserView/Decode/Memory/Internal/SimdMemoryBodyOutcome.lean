/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PlainMemoryOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpMemoryNoME
import all IsaWitness.Std.Kit.LoadStore.SIMDFP
import all IsaWitness.Std.Kit.LoadStore.SIMDFPLoad
import all IsaWitness.Std.Kit.Memory.Internal.AccDescASIMD

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.SimdAccess IsaWitness.Std.LdstKit IsaWitness.Std.Mem

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

theorem simdSpeTail_ready (s : State) (phase : CycleExecReady s) :
    speSIMDFPTail.run s = .ok () s := by
  simp only [speSIMDFPTail, Prog.run_test, ((cycleExecReady_iff _).1 phase).1.off.speIdle,
    Bool.false_eq_true, ite_false, Prog.run_done]

theorem loadVectorThen_ready (size : VectorTransferSize) (rt : Fin 32) (va : BitVec 64)
    (acc : AccessDescriptor) (k : Prog) (s : State) (phase : CycleExecReady s)
    (memory : MemoryTransferOutcome (Mem_read va size.bytes acc) s CycleEpilogueReady)
    (tail : ∀ t, CycleExecReady t → MemoryBodyOutcome CycleExecReady (k.run t)) :
    MemoryBodyOutcome CycleExecReady ((loadVectorThen size rt va acc k).run s) := by
  rcases memory with ⟨v, t, read, regs⟩ | ⟨t, taken, done⟩
  · obtain ⟨u, wrote, valid⟩ := cycleExecReady_writeV rt (fun _ => v) t (cycleExecReady_sameRegs regs phase)
    simp only [loadVectorThen, Prog.run_call, Call.run, Mem.Call.run, read, Prog.thenProg_run,
      bind, EStateM.bind, wrote]
    exact tail u valid
  · exact .inr ⟨t, by simp only [loadVectorThen, Prog.run_call, Call.run, Mem.Call.run, taken], done⟩

theorem storeVectorThen_ready (size : VectorTransferSize) (rt : Fin 32) (va : BitVec 64)
    (acc : AccessDescriptor) (k : Prog) (s : State) (phase : CycleExecReady s)
    (memory : MemoryTransferOutcome (Mem_set va size.bytes acc (SimdReg.readV rt size.bits s.regs)) s CycleEpilogueReady)
    (tail : ∀ t, CycleExecReady t → MemoryBodyOutcome CycleExecReady (k.run t)) :
    MemoryBodyOutcome CycleExecReady ((storeVectorThen size rt va acc k).run s) := by
  rcases memory with ⟨⟨⟩, t, wrote, regs⟩ | ⟨t, taken, done⟩
  · simpa only [storeVectorThen, Prog.run_peek, Prog.run_call, Call.run, Mem.Call.run, wrote] using
      tail t (cycleExecReady_sameRegs regs phase)
  · exact .inr ⟨t, by simp only [storeVectorThen, Prog.run_peek, Prog.run_call, Call.run, Mem.Call.run, taken], done⟩

theorem simdMemoryBase_ready (first second : Nat) (op : MemOp) (rn : BitVec 5) (tag : Bool)
    (adjust : AccessDescriptor → AccessDescriptor) (k : AccessDescriptor → BitVec 64 → Prog) (s : State)
    (check : rn.toNat = 31 → spBad (simdMemoryBaseState first second s).regs = true →
      ∃ t, AArch64_SPAlignmentFault () (spCheckState (simdMemoryBaseState first second s)) =
        .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t)
    (payload : ∀ va before, SimdMemoryAddress rn (simdMemoryBaseState first second s) va before →
      MemoryBodyOutcome CycleExecReady ((k (adjust (simdMemoryAccess first second op tag s)) va).run before)) :
    MemoryBodyOutcome CycleExecReady ((vectorMemoryBaseProg first second op rn tag adjust k).run s) := by
  simp only [vectorMemoryBaseProg, Prog.run_bump, accASIMDProg_run]
  exact baseProg_memoryOutcome rn _ (simdMemoryBaseState first second s) check payload

end IsaWitness.Std.UserView.Decode
end
