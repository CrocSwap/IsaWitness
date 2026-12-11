/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdStructureSingleNoME
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdMemoryBodyOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdStructureSingleNoME
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructure
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdStructureNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryBodyOutcome
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureAccess
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.SimdReg IsaWitness.Std.SimdLength IsaWitness.Std.VectorEnable IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

def StructureLaneReady (sz : StructureSize) (load : Bool) (addr : BitVec 64)
    (acc : AccessDescriptor) (e : Nat) (rt : Fin 32) (s : State) (Stable : State → Prop) : Prop :=
  if load then
    (∃ lane t, Mem_read addr sz.lane.bytes acc s = .ok lane t ∧ Stable t) ∨
      ∃ t, Mem_read addr sz.lane.bytes acc s = .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t
  else
    let v := structureElemRead sz e (SimdReg.readV rt sz.bits s.regs)
    (∃ t, Mem_set addr sz.lane.bytes acc v s = .ok () t ∧ Stable t) ∨
      ∃ t, Mem_set addr sz.lane.bytes acc v s = .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t

private theorem structureElement_ready (sz : StructureSize) (load : Bool) (base : BitVec 64)
    (acc : AccessDescriptor) (e : Nat) (cursor : StructureCursor) (k : StructureCursor → Prog)
    (s : State) (Stable : State → Prop)
    (access : StructureLaneReady sz load (base + cursor.1) acc e cursor.2 s Stable)
    (vectorFrame : ∀ t u, Stable t → (CycleExecReady t → CycleExecReady u) → u.mem = t.mem → withoutVectorRegs u.regs = withoutVectorRegs t.regs → Stable u)
    (next : ∀ t, Stable t → MemoryBodyOutcome CycleExecReady
      ((k (BitVec.addInt cursor.1 sz.lane.bytes, rotateRegister cursor.2 1)).run t)) :
    MemoryBodyOutcome CycleExecReady ((elementProg sz load base acc e cursor k).run s) := by
  cases load
  · simp only [elementProg, Bool.false_eq_true, ite_false, storeStructureLane, Prog.run_peek, Prog.run_call, IsaWitness.Std.Call.run, Mem.Call.run]
    rcases access with ⟨t, completed, valid⟩ | ⟨t, fault, done⟩
    · simpa only [completed] using next t valid
    · exact .inr ⟨t, by simp only [fault], done⟩
  · simp only [elementProg, ite_true, loadStructureLane, Prog.run_peek, Prog.run_call, IsaWitness.Std.Call.run, Mem.Call.run]
    rcases access with ⟨lane, t, completed, valid⟩ | ⟨t, fault, done⟩
    · obtain ⟨u, written, mem, regs⟩ := vectorWriter_frame cursor.2
        (fun _ => structureElemPut sz e (SimdReg.readV cursor.2 sz.bits s.regs) lane) t
      have carry (phase : CycleExecReady t) : CycleExecReady u := by
        obtain ⟨after, actual, live⟩ := cycleExecReady_writeV cursor.2
          (fun _ => structureElemPut sz e (SimdReg.readV cursor.2 sz.bits s.regs) lane) t phase
        have same := (EStateM.Result.ok.inj (written.symm.trans actual)).2
        exact same.symm ▸ live
      simpa only [completed, Prog.thenProg_run, bind_okS written] using next u (vectorFrame t u valid carry mem regs)
    · exact .inr ⟨t, by simp only [fault], done⟩


private theorem structureRegisterRange_ready (sz : StructureSize) (load : Bool)
    (base : BitVec 64) (acc : AccessDescriptor) (e limit : Nat)
    (Stable : State → Prop)
    (read : ∀ i < limit, ∀ rt t, Stable t →
      StructureLaneReady sz load (base + structureLaneOffset sz i) acc e rt t Stable)
    (vectorFrame : ∀ t u, Stable t → (CycleExecReady t → CycleExecReady u) → u.mem = t.mem → withoutVectorRegs u.regs = withoutVectorRegs t.regs → Stable u)
    (count start i : Nat) (rt : Fin 32) (k : StructureCursor → Prog) (s : State)
    (stable : Stable s) (bound : i + count ≤ limit)
    (finish : ∀ r t, Stable t → MemoryBodyOutcome CycleExecReady ((k (structureLaneOffset sz (i + count), r)).run t)) :
    MemoryBodyOutcome CycleExecReady ((RangeTransfer.programFrom start count (fun _ => elementProg sz load base acc e)
      (structureLaneOffset sz i, rt) k).run s) := by
  induction count generalizing start i rt s with
  | zero => exact finish rt s stable
  | succ count ih =>
    simp only [RangeTransfer.programFrom]
    have ihBound : i < limit := by omega
    refine structureElement_ready sz load base acc e (structureLaneOffset sz i, rt)
      (fun cursor => RangeTransfer.programFrom (start + 1) count
        (fun _ => elementProg sz load base acc e) cursor k) s Stable
      (read i ihBound rt s stable) vectorFrame ?_
    intro t keeps
    dsimp only
    rw [structureLaneOffset_next]
    refine ih (start + 1) (i + 1) _ t keeps (by omega) ?_
    intro r u valid
    simpa only [show i + 1 + count = i + (count + 1) by omega] using finish r u valid

private theorem structureElementRange_ready (sz : StructureSize) (load : Bool) (base : BitVec 64)
    (acc : AccessDescriptor) (registers limit : Nat) (rt : Fin 32) (Stable : State → Prop)
    (read : ∀ i < limit, ∀ e r t, Stable t →
      StructureLaneReady sz load (base + structureLaneOffset sz i) acc e r t Stable)
    (vectorFrame : ∀ t u, Stable t → (CycleExecReady t → CycleExecReady u) → u.mem = t.mem → withoutVectorRegs u.regs = withoutVectorRegs t.regs → Stable u)
    (count start i : Nat) (k : BitVec 64 → Prog) (s : State) (stable : Stable s)
    (bound : i + count * registers ≤ limit)
    (finish : ∀ t, Stable t → MemoryBodyOutcome CycleExecReady ((k (structureLaneOffset sz (i + count * registers))).run t)) :
    MemoryBodyOutcome CycleExecReady ((RangeTransfer.programFrom start count
      (fun e a rest => structureRegisters sz load base acc registers e (a, rt) (fun cursor => rest cursor.1))
      (structureLaneOffset sz i) k).run s) := by
  induction count generalizing start i s with
  | zero => simpa only [RangeTransfer.programFrom, Nat.zero_mul, Nat.add_zero] using finish s stable
  | succ count ih =>
    simp only [RangeTransfer.programFrom, structureRegisters, RangeTransfer.program]
    refine structureRegisterRange_ready sz load base acc start limit Stable
      (fun j bound r t valid => read j bound start r t valid) vectorFrame registers 0 i rt _ s stable (by
        rw [Nat.succ_mul] at bound
        omega) ?_
    intro _ t valid
    refine ih (start + 1) (i + registers) t valid (by rw [Nat.succ_mul] at bound; omega) ?_
    intro u kept
    simpa only [show i + registers + count * registers = i + (count + 1) * registers by rw [Nat.succ_mul]; omega]
      using finish u kept

private theorem structureRepeatRange_ready (sz : StructureSize) (load : Bool) (base : BitVec 64)
    (acc : AccessDescriptor) (registers limit : Nat) (rt : Fin 32) (Stable : State → Prop)
    (read : ∀ i < limit, ∀ e r t, Stable t →
      StructureLaneReady sz load (base + structureLaneOffset sz i) acc e r t Stable)
    (vectorFrame : ∀ t u, Stable t → (CycleExecReady t → CycleExecReady u) → u.mem = t.mem → withoutVectorRegs u.regs = withoutVectorRegs t.regs → Stable u)
    (count start i : Nat) (k : BitVec 64 → Prog) (s : State) (stable : Stable s)
    (bound : i + count * (sz.elements * registers) ≤ limit)
    (finish : ∀ t, Stable t → MemoryBodyOutcome CycleExecReady ((k (structureLaneOffset sz (i + count * (sz.elements * registers)))).run t)) :
    MemoryBodyOutcome CycleExecReady ((RangeTransfer.programFrom start count
      (fun r a rest => structureElements sz load base acc registers (rotateRegister rt r) a rest)
      (structureLaneOffset sz i) k).run s) := by
  induction count generalizing start i s with
  | zero => simpa only [RangeTransfer.programFrom, Nat.zero_mul, Nat.add_zero] using finish s stable
  | succ count ih =>
    simp only [RangeTransfer.programFrom, structureElements, RangeTransfer.program]
    refine structureElementRange_ready sz load base acc registers limit (rotateRegister rt start) Stable
      read vectorFrame sz.elements 0 i _ s stable (by rw [Nat.succ_mul] at bound; omega) ?_
    intro t valid
    refine ih (start + 1) (i + sz.elements * registers) t valid (by rw [Nat.succ_mul] at bound; omega) ?_
    intro u kept
    simpa only [show i + sz.elements * registers + count * (sz.elements * registers) =
      i + (count + 1) * (sz.elements * registers) by rw [Nat.succ_mul]; omega] using finish u kept

/-- The exact structure loop visits only its own lanes and stops on an actual taken exception. -/
theorem structureTransfers_ready (sz : StructureSize) (shape : StructureShape) (load : Bool)
    (base : BitVec 64) (acc : AccessDescriptor) (rt : Fin 32) (k : BitVec 64 → Prog) (s : State) (Stable : State → Prop)
    (stable : Stable s)
    (read : ∀ i < shape.repeats * (sz.elements * shape.registers), ∀ e r t, Stable t →
      StructureLaneReady sz load (base + structureLaneOffset sz i) acc e r t Stable)
    (vectorFrame : ∀ t u, Stable t → (CycleExecReady t → CycleExecReady u) → u.mem = t.mem → withoutVectorRegs u.regs = withoutVectorRegs t.regs → Stable u)
    (finish : ∀ addr t, Stable t → MemoryBodyOutcome CycleExecReady ((k addr).run t)) :
    MemoryBodyOutcome CycleExecReady ((structureTransfers sz shape load base acc rt 0#64 k).run s) := by
  rw [show (0#64) = structureLaneOffset sz 0 by simp [structureLaneOffset]]
  unfold structureTransfers RangeTransfer.program
  exact structureRepeatRange_ready sz load base acc shape.registers _ rt Stable read vectorFrame
    shape.repeats 0 0 k s stable (by simp only [Nat.zero_add, Nat.le_refl]) (fun t valid => finish _ t valid)

theorem singleStructureTransfer_ready (load : Bool) (format : SingleStructureFormat load)
    (rt : Fin 32) (base : BitVec 64) (acc : AccessDescriptor) (finish : BitVec 64 → Prog)
    (s : State) (memory : StructureLaneReady (singleStructureSize format) load base acc
      (singleStructureIndex format) rt s CycleExecReady)
    (returns : ∀ stride t, CycleExecReady t → MemoryBodyOutcome CycleExecReady ((finish stride).run t)) :
    MemoryBodyOutcome CycleExecReady ((transferProg load format rt base acc finish).run s) := by
  cases format with
  | lane width index =>
    let sz : StructureSize := ⟨true, width⟩
    let tail := finish (BitVec.ofNat 64 width.bytes)
    have access : StructureLaneReady sz load (base + 0#64) acc index.val rt s CycleExecReady := by
      rw [BitVec.add_zero]
      exact memory
    have checked := structureElement_ready sz load base acc index.val (0#64, rt) (fun _ => tail) s
      CycleExecReady access (fun _ _ live carry _ _ => carry live)
      (fun t live => returns (BitVec.ofNat 64 width.bytes) t live)
    simpa only [elementProg, BitVec.add_zero, transferProg] using checked
  | replicate sz =>
    simp only [StructureLaneReady, ite_true, singleStructureSize] at memory
    change MemoryBodyOutcome CycleExecReady (((Mem_read base sz.lane.bytes acc) >>= fun lane =>
      ((SimdReg.writeV rt (fun _ => repeatedLane sz lane)).thenProg
        (finish (BitVec.ofNat 64 sz.lane.bytes))).run) s)
    rcases memory with ⟨value, t, read, live⟩ | ⟨t, fault, done⟩
    · obtain ⟨u, written, valid⟩ := cycleExecReady_writeV rt (fun _ => repeatedLane sz value) t live
      rw [bind_okS read, Prog.thenProg_run, bind_okS written]
      exact returns _ _ valid
    · exact .inr ⟨t, by simp only [Bind.bind, EStateM.bind, fault], done⟩

private theorem structureExit_ready (rn : BitVec 5) (post : Option (BitVec 5)) (base stride : BitVec 64)
    (s : State) (live : CycleExecReady s) :
    MemoryBodyOutcome CycleExecReady ((structureExitProg rn post base stride).run s) := by
  have wrote (va : BitVec 64) : MemoryBodyOutcome CycleExecReady ((writeBaseProg rn va).run s) := by
    unfold writeBaseProg
    split
    · exact .inl ⟨(), _, rfl, cycleExecReady_writeSP_EL0 s va live⟩
    · exact .inl ⟨(), _, rfl, cycleExecReady_writeX64 s live rn va⟩
  cases post with
  | none => exact .inl ⟨(), s, simdSpeTail_ready s live, live⟩
  | some rm =>
    simp only [structureExitProg, Prog.thenProg_run, bind_okS (simdSpeTail_ready s live), postProg]
    split
    · exact wrote _
    · exact wrote _

end IsaWitness.Std.UserView.Decode
end
