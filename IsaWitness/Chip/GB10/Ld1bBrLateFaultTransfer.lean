/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrSparseRelease
public import IsaWitness.Chip.GB10.SveSparseLoadTerminal
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.Ld1bBrReady
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body

open IsaWitness.Std.Cycle IsaWitness.Std.Leak
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBr IsaWitness.Std.Forms.Sve.Bytes
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Chip
namespace IsaWitness.Chip.GB10.Ld1bBrRegistry
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

public theorem late_fault_transfer (u : State)
    (hr : u.regs = (dispatched 0x25#16 2047#64).regs) (hm : u.mem = (start 0x25#16 2047#64).mem)
    (acc : AccessDescriptor) (hq : SveByteReadQ u 1 acc) (data : BitVec 8) (init : BitVec 128) :
    ∃ t, (load 0x25#16 0 16 (address (2047#64,2047#64)) acc data init).run u =
      .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t ∧ BttNotReset t.regs ∧
      t.mem = u.mem ∧ EventsPrefix u t ∧ dataVATraceV3 (eventDelta u t) = [(some 4094, 1, false)] := by
  exact sve_sparse_load_terminal (Ld1bRegistry.cfg_setup 0x25#16 2047#64 1899 (some 123) hr) hm
    (by rw [hr]; rfl) (Ld1bRegistry.ram_setup 0x25#16 2047#64 1899 (some 123) hr hm)
    (Ld1bRegistry.mem_setup 0x25#16 2047#64 1899 (some 123) hr)
    (Ld1bRegistry.inv_setup 0x25#16 2047#64 1899 (some 123) hr []) hq
    (address (2047#64,2047#64)) (by decide) (by decide) 0 data init
    (by rw [hr]; exact thisInstrA64_iff.2 rfl) (by rw [hr]; exact start_matches 0x25#16 2047#64)

end IsaWitness.Chip.GB10.Ld1bBrRegistry
