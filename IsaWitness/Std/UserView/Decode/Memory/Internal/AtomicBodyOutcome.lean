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

public import IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicTransferNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.AtomicTransferNoME
public import IsaWitness.Std.UserView.Decode.Memory.Internal.OrderedBodyOutcome

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Regime

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false



def AtomicStackOutcome (rn : BitVec 5) (s : State) : Prop :=
  rn.toNat = 31 → spBad s.regs = true →
    ∃ t, AArch64_SPAlignmentFault () (spCheckState s) =
      .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t

def AtomicPayloadOutcome (bits : Nat) (rn : BitVec 5) (s : State) (acc : AccessDescriptor) : Prop :=
  ∀ va before, SimdMemoryAddress rn s va before → ∀ (cmp operand : BitVec bits) cut,
    cut.regs = before.regs → cut.mem = before.mem →
    MemoryTransferOutcome (MemAtomic va cmp operand acc) cut CycleEpilogueReady

private theorem atomicPayload_ready {bits : Nat} {va : BitVec 64} {s : State}
    (acc : AccessDescriptor) (cmp operand : BitVec bits) (tail : BitVec bits → Prog)
    (actual : MemoryTransferOutcome (MemAtomic va cmp operand acc) s CycleEpilogueReady)
    (phase : CycleExecReady s)
    (rest : ∀ value t, CycleExecReady t → MemoryBodyOutcome CycleExecReady ((tail value).run t)) :
    MemoryBodyOutcome CycleExecReady ((.call (fun _ => .mem (.atomic va cmp operand acc)) tail : Prog).run s) := by
  simp only [Prog.run_call, Call.run, Mem.Call.run]
  rcases actual with ⟨v, t, returned, same⟩ | ⟨t, taken, endReady⟩
  · simpa only [returned] using rest v t (cycleExecReady_sameRegs same phase)
  · exact .inr ⟨t, by simp only [taken], endReady⟩

private theorem atomicTail_ready (ar : BitVec 1) (isLoad : Bool) (s : State) (phase : CycleExecReady s) :
    MemoryBodyOutcome CycleExecReady ((speExtendedTail ar 0#1 1#1 isLoad).run s) :=
  .inl ⟨(), s, speExtendedTail_ready _ _ _ _ _ phase, phase⟩

theorem casSingleProg_ready (acquire release : Bool) (dsz regsize : Nat) (rn rs rt : BitVec 5) (s : State)
    (phase : CycleExecReady s)
    (stack : AtomicStackOutcome rn (atomicBaseState 4027 s))
    (payload : AtomicPayloadOutcome dsz rn (atomicBaseState 4027 s)
      (atomicAccess .MemAtomicOp_CAS acquire release (rn.toNat != 31) 4027 s)) :
    MemoryBodyOutcome CycleExecReady ((casSingleProg acquire release dsz regsize rn rs rt).run s) := by
  simp only [casSingleProg, Prog.run_bump, accAtomicOpProg, accDescProg_run, Prog.run_peek]
  refine baseProg_memoryOutcome rn _ _ stack ?_
  intro va before picked
  refine atomicPayload_ready _ _ _ _ (payload va before picked _ _ before rfl rfl) ?_ ?_
  · exact cycleExecReady_sameRegs (picked.regs.trans (atomicBaseState_regs 4027 s)) phase
  intro value t ready
  simp only [setX, Prog.run_setRegs]
  exact atomicTail_ready _ _ _ (cycleExecReady_writeX64 t ready _ _)

theorem atomicLdProg_ready (acquire release isLoad : Bool) (op : MemAtomicOp)
    (dsz regsize : Nat) (rn rs rt : BitVec 5) (s : State)
    (phase : CycleExecReady s)
    (stack : AtomicStackOutcome rn (atomicBaseState 4367 s))
    (payload : AtomicPayloadOutcome dsz rn (atomicBaseState 4367 s)
      (atomicAccess op acquire release (rn.toNat != 31) 4367 s)) :
    MemoryBodyOutcome CycleExecReady ((atomicLdProg acquire release isLoad op dsz regsize rn rs rt).run s) := by
  simp only [atomicLdProg, Prog.run_bump, accAtomicOpProg, accDescProg_run, Prog.run_peek]
  refine baseProg_memoryOutcome rn _ _ stack ?_
  intro va before picked
  simp only [Prog.run_choose]
  refine atomicPayload_ready _ _ _ _ (payload va before picked _ _ _ (bump_regs _ _) rfl) ?_ ?_
  · exact cycleExecReady_sameRegs ((bump_regs _ _).trans (picked.regs.trans (atomicBaseState_regs 4367 s))) phase
  intro value t ready
  split
  · simp only [setX, Prog.run_setRegs]
    exact atomicTail_ready _ _ _ (cycleExecReady_writeX64 t ready _ _)
  · exact atomicTail_ready _ _ _ ready

theorem swpSingleProg_ready (acquire release : Bool) (dsz regsize : Nat) (rn rs rt : BitVec 5) (s : State)
    (phase : CycleExecReady s)
    (stack : AtomicStackOutcome rn (atomicBaseState 5017 s))
    (payload : AtomicPayloadOutcome dsz rn (atomicBaseState 5017 s)
      (atomicAccess .MemAtomicOp_SWP acquire release (rn.toNat != 31) 5017 s)) :
    MemoryBodyOutcome CycleExecReady ((swpSingleProg acquire release dsz regsize rn rs rt).run s) := by
  simp only [swpSingleProg, Prog.run_bump, accAtomicOpProg, accDescProg_run]
  refine baseProg_memoryOutcome rn _ _ stack ?_
  intro va before picked
  simp only [Prog.run_peek, Prog.run_choose]
  refine atomicPayload_ready _ _ _ _ (payload va before picked _ _ _ (bump_regs _ _) rfl) ?_ ?_
  · exact cycleExecReady_sameRegs ((bump_regs _ _).trans (picked.regs.trans (atomicBaseState_regs 5017 s))) phase
  intro value t ready
  simp only [setX, Prog.run_setRegs]
  exact atomicTail_ready _ _ _ (cycleExecReady_writeX64 t ready _ _)

end IsaWitness.Std.UserView.Decode
end
