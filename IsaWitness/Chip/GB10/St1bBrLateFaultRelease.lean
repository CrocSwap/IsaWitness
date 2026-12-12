/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrExactQuery
public import IsaWitness.Chip.GB10.St1bBrSparseRelease
import all IsaWitness.Chip.GB10.St1bBrSparseGate
public import IsaWitness.Chip.GB10.SveSparseStoreTerminal
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Chip.GB10.SveCntdTerminal
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Chip.GB10.St1bBrReady
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryMemory
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Forms.Sve.Bytes.StoreCompleted
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.UserView.Decode.Forms.Internal.EodProgramNoME
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Base.Schema.Defs

namespace IsaWitness.Chip.GB10.St1bBrRegistry
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak.Sve IsaWitness.Std.Translate
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open Forms.Sve Forms.Sve.Bytes Forms.Sve.St1bBr RegistryV2 RegistryV2.Sve SimdLength
set_option maxRecDepth 18000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1800000
set_option autoImplicit false

namespace Sparse
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak

/-- The indexed walk writes lane zero, skips lane one, and faults on lane
two. The write remains visible and lane five produces no event. -/
public theorem late_transfer (u : State) (seed : AccessDescriptor)
    (hr : u.regs = Ld1bRegistry.regsAt 0x25 2047 2095 (some 0xab) CntbRegistry.start.regs)
    (hm : u.mem = (start 0x25 2047).mem) :
    let walk := Bytes.store 0x25#16 0xab#128 8 16 (address (2047,2047))
      (Mem.accSVEV2 .MemOp_STORE false true true seed u.regs)
    (DecoderOutcome walk.run u ∧ CntdTerminal walk.run u) ∧
    ∃ t, walk.run u = .error (.User (.Error_ExceptionTaken ())) t ∧
      u.mem.get? 0x20ffe = some 0#8 ∧ t.mem = u.mem.insert 0x20ffe 0xab#8 ∧
      t.mem.get? 0x20ffe = some 0xab#8 ∧ EventsPrefix u t ∧
      dataVATraceV3 (eventDelta u t) = [(some 4094, 1, true)] := by
  have cfg := Ld1bRegistry.cfg_setup 0x25 2047 2095 (some 0xab) hr
  have ha : u.regs.PSTATE.nRW = 0#1 := by rw [hr]; rfl
  have ram := Ld1bRegistry.ram_setup 0x25 2047 2095 (some 0xab) hr hm
  have mem := Ld1bRegistry.mem_setup 0x25 2047 2095 (some 0xab) hr
  have inv := Ld1bRegistry.inv_setup 0x25 2047 2095 (some 0xab) hr []
  have hq := sveByteWriteQ_accSVEV2 u false true true seed
  have enc : ThisInstrA64 u.regs := by rw [hr]; exact thisInstrA64_iff.2 rfl
  have mt : IsaWitness.Chip.MatchesChipFull gb10 u.regs := by rw [hr]; exact (vheWitnessMatches (-1)).full
  obtain ⟨t,ran,epi,keeps,effects⟩ := sve_sparse_store_terminal cfg hm ha ram mem inv hq
    (address (2047,2047)) (by decide) (by decide) inv.1.1.1 enc mt
  intro walk
  refine ⟨⟨cycleDecodeOutcome_of_taken ran epi,terminalUser ran rfl ?_⟩,t,ran,effects⟩
  intro _
  rw [ran]
  exact keeps

/-- Full selected decoder release for the indexed partial write. -/
public theorem late_fault_release :
    let s := start 0x25 2047
    (decoder Empty).select query = some st1bBrKey ∧
    Ready st1bBr s ∧ CycleExecReady s ∧ ThisInstrA64 s.regs ∧ MatchesChipFull gb10 s.regs ∧
    (lengthAt s.regs).toNat = 128 ∧ Mask.anyActive (pValue (pg fields) 16 s.regs) (width fields) = true ∧
    (∃ e, lookup inventory st1bBrKey = some e ∧ WordResult e query.word s) ∧
    ∀ (real : Type) [SailReal real],
      DecoderOutcome (__DecodeExecute (real := real) .__A64 query.word) s ∧
      CntdTerminal (__DecodeExecute (real := real) .__A64 query.word) s := by
  exact selected_walk 0x25 2047 (by decide) fun u seed hr hm => (late_transfer u seed hr hm).1

end Sparse
end IsaWitness.Chip.GB10.St1bBrRegistry
