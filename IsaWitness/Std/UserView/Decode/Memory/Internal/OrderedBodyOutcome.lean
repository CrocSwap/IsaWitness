/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.Ordered
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpMemoryNoME

import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpMemoryNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import IsaWitness.Std.Model.Regime

public import IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTransferNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedTransferNoME
public import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PlainMemoryOutcome

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false


theorem speExtendedTail_ready (ar excl atom : BitVec 1) (load : Bool) (s : State) (phase : CycleExecReady s) :
    (speExtendedTail ar excl atom load).run s = .ok () s := by
  simp only [speExtendedTail, Prog.run_test, ((cycleExecReady_iff _).1 phase).1.off.speIdle,
    Bool.false_eq_true, ite_false, Prog.run_done]

theorem orderedLoadProg_ready (dsz regsize : Nat) (rn rt : BitVec 5) (s : State)
    (phase : CycleExecReady s)
    (stack : rn.toNat = 31 → spBad (orderedBaseState s).regs = true →
      ∃ t, AArch64_SPAlignmentFault () (spCheckState (orderedBaseState s)) =
        .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t)
    (memory : ∀ va before, SimdMemoryAddress rn (orderedBaseState s) va before →
      let action := Mem_read va (dbytes dsz) (orderedAccess .MemOp_LOAD (rn.toNat != 31) s)
      MemoryTransferOutcome action before CycleEpilogueReady) :
    MemoryBodyOutcome CycleExecReady ((orderedLoadProg dsz regsize false rn rt).run s) := by
  have payload (va : BitVec 64) (before : State) (selected : SimdMemoryAddress rn (orderedBaseState s) va before) :
      MemoryBodyOutcome CycleExecReady ((.call (fun _ => .mem (.read va (dbytes dsz) (orderedAccess .MemOp_LOAD (rn.toNat != 31) s)))
        (fun data => setX rt (loadVal dsz regsize false (Sail.BitVec.castWidth data))
          (speExtendedTail 1#1 0#1 0#1 true)) : Prog).run before) := by
    simp only [Prog.run_call, Call.run, Mem.Call.run]
    rcases memory va before selected with ⟨v, t, read, regs⟩ | ⟨t, fault, endReady⟩
    · have valid := cycleExecReady_sameRegs (regs.trans (selected.regs.trans (orderedBaseState_regs s))) phase
      have next := cycleExecReady_writeX64 t valid rt (loadVal dsz regsize false (Sail.BitVec.castWidth v))
      simp only [read, setX, Prog.run_setRegs]
      exact .inl ⟨(), _, speExtendedTail_ready _ _ _ _ _ next, next⟩
    · exact .inr ⟨t, by simp only [fault], endReady⟩
  simp only [orderedLoadProg, Prog.run_bump, Bool.false_eq_true, ite_false, accAcqRelProg, accDescProg_run]
  exact baseProg_memoryOutcome rn _ (orderedBaseState s) stack payload


theorem orderedStoreProg_ready (dsz : Nat) (rn rt : BitVec 5) (s : State)
    (phase : CycleExecReady s)
    (stack : rn.toNat = 31 → spBad (orderedBaseState s).regs = true →
      ∃ t, AArch64_SPAlignmentFault () (spCheckState (orderedBaseState s)) =
        .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t)
    (memory : ∀ va before, SimdMemoryAddress rn (orderedBaseState s) va before →
      let action := Mem_set (BitVec.addInt va 0) (dbytes dsz) (orderedAccess .MemOp_STORE (rn.toNat != 31) s)
        (Sail.BitVec.castWidth (storeData dsz rt before.regs))
      MemoryTransferOutcome action before CycleEpilogueReady) :
    MemoryBodyOutcome CycleExecReady ((orderedStoreProg dsz false rn rt 0).run s) := by
  have payload (va : BitVec 64) (before : State) (selected : SimdMemoryAddress rn (orderedBaseState s) va before) :
      MemoryBodyOutcome CycleExecReady ((.peek (storeData dsz rt) fun data =>
        .call (fun _ => .mem (.write (BitVec.addInt va 0) (dbytes dsz)
          (orderedAccess .MemOp_STORE (rn.toNat != 31) s) (Sail.BitVec.castWidth data)))
          fun _ => speExtendedTail 1#1 0#1 0#1 false : Prog).run before) := by
    simp only [Prog.run_peek, Prog.run_call, Call.run, Mem.Call.run]
    rcases memory va before selected with ⟨⟨⟩, t, wrote, regs⟩ | ⟨t, fault, endReady⟩
    · have valid := cycleExecReady_sameRegs (regs.trans (selected.regs.trans (orderedBaseState_regs s))) phase
      simp only [wrote]
      exact .inl ⟨(), t, speExtendedTail_ready _ _ _ _ _ valid, valid⟩
    · exact .inr ⟨t, by simp only [fault], endReady⟩
  simp only [orderedStoreProg, Prog.run_bump, Bool.false_eq_true, ite_false, accAcqRelProg, accDescProg_run]
  exact baseProg_memoryOutcome rn _ (orderedBaseState s) stack payload

end IsaWitness.Std.UserView.Decode
end
