/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bRegistryFault
public import IsaWitness.Chip.GB10.Ld1bRegistryInv
public import IsaWitness.Std.Forms.Sve.St1bBi.Body
public import IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Chip.GB10.St1bRegistryGate
import all IsaWitness.Chip.GB10.St1bRegistryStore
import all IsaWitness.Chip.GB10.St1bRegistryFault

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.St1bRegistry
set_option autoImplicit false
set_option maxRecDepth 18000

/-- The same selected ST1B query supplies the pre-store state and the final fault state. -/
public theorem receipt_input :
    ∃ (q : Query) (s : State), q.word = 0xe400e000#32 ∧ q.floor = -1 ∧
      (∀ p ∈ patterns, p.active q.word q.floor → Ready p.descriptor s) ∧
      s.regs = SimdReg.updateZ 0 0xab#2048 (Ld1bRegistry.start 0x25#16 4094#64).regs ∧
      s.mem = CntbRegistry.start.mem ∧ (decoder Empty).select q = some st1bBiKey ∧
      (∃ (u : State) (acc : AccessDescriptor),
        u.regs = Ld1bRegistry.regsAt 0x25#16 4094#64 2148 (some 0xab#2048) CntbRegistry.start.regs ∧
        u.mem = s.mem ∧ u.events = s.events ∧ SveByteWriteQ u 1 acc ∧
        ∀ (real : Type) [SailReal real] (pc : Int),
          (__DecodeA64 (real := real) pc q.word : SailM Unit) s =
          (store 0x25#16 0xab#128 8 16 (address 0 16 4094#64) acc).run u) ∧
      ∃ t : State, s.mem.get? 0x20ffe = some 0#8 ∧ t.mem = s.mem.insert 0x20ffe 0xab#8 ∧
        t.mem.get? 0x20ffe = some 0xab#8 ∧ EventsPrefix s t ∧
        dataVATraceV3 (eventDelta s t) = [(some 4094, 1, true)] ∧
        ∀ (real : Type) [SailReal real] (pc : Int),
          (__DecodeA64 (real := real) pc q.word : SailM Unit) s =
            .error (.User (.Error_ExceptionTaken ())) t :=
  ⟨query, start, rfl, rfl, query_ready, rfl, rfl, pattern_first masks_separated row_mem row_active,
    decoded_to_store, sparse_decoder⟩

end IsaWitness.Chip.GB10.St1bRegistry
