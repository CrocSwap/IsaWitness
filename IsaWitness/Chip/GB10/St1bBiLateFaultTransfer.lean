/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Chip.GB10.SveSparseStoreTerminal
public import IsaWitness.Chip.GB10.SveCntdTerminal
import all IsaWitness.Chip.GB10.SveCntdTerminal
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
public import IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
public import IsaWitness.Chip.GB10.CycleWitness
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Forms.Sve.Write.Predicate
public import IsaWitness.Std.Forms.Sve.St1bBi.Body
public import IsaWitness.Chip.GB10.Ld1bRegistryMemory
public import IsaWitness.Chip.GB10.OffWitness
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Arch.Translate.Defs.Facts
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Base.Schema.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Mem.Store

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.Leak.Sve


open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip

private theorem taken_outcome {action : SailM Unit} {s t : State}
    (actual : action s = .error (.User (.Error_ExceptionTaken ())) t)
    (ready : CycleEpilogueReady t) : DecoderOutcome action s := by
  unfold DecoderOutcome
  exact cycleDecodeOutcome_of_taken (I := CycleExecReady) actual ready

/-- Lane 0 writes before lane 2 aborts for every descriptor seed. -/
public theorem st1bBi_late_fault_transfer (u : State) (seed : AccessDescriptor)
    (hr : u.regs = Ld1bRegistry.regsAt 0x25 4094 2148 (some 0xab) CntbRegistry.start.regs)
    (initial : u.mem = CntbRegistry.start.mem) (phase : CycleExecReady u) :
    let walk := Forms.Sve.Bytes.store 0x25#16 0xab#128 8 16
        (Forms.Sve.St1bBi.address 0 16 4094#64)
        (Mem.accSVEV2 .MemOp_STORE false true true seed u.regs)
    DecoderOutcome walk.run u ∧ CntdTerminal walk.run u ∧
    ∃ z : State, walk.run u = .error (.User (.Error_ExceptionTaken ())) z ∧
      u.mem.get? 0x20ffe = some 0#8 ∧ z.mem = u.mem.insert 0x20ffe 0xab#8 ∧
      z.mem.get? 0x20ffe = some 0xab#8 ∧
      EventsPrefix u z ∧ dataVATraceV3 (eventDelta u z) = [(some 4094, 1, true)] := by
  have latch : ThisInstrA64 u.regs := by rw [hr]; exact thisInstrA64_iff.2 rfl
  have mt : MatchesChipFull gb10 u.regs := by rw [hr]; exact (vheWitnessMatches (-1)).full
  obtain ⟨z, bad, ep, btt, effects⟩ := sve_sparse_store_terminal (Ld1bRegistry.cfg_setup 0x25 4094 2148 (some 0xab) hr)
    initial (by rw [hr]; rfl) (Ld1bRegistry.ram_setup 0x25 4094 2148 (some 0xab) hr initial)
    (Ld1bRegistry.mem_setup 0x25 4094 2148 (some 0xab) hr)
    (Ld1bRegistry.inv_setup 0x25 4094 2148 (some 0xab) hr [])
    (sveByteWriteQ_accSVEV2 u false true true seed)
    (Forms.Sve.St1bBi.address 0 16 4094#64) (by decide) (by decide) phase latch mt
  refine ⟨taken_outcome bad ep, terminalUser bad (by rfl) ?_, z, bad, effects⟩
  intro _
  rw [bad]
  exact btt

end IsaWitness.Chip.GB10
