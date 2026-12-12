/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bFaultReceipt
public import IsaWitness.Chip.GB10.St1bBrSparse
import all IsaWitness.Chip.GB10.St1bBrSparse
import all IsaWitness.Chip.GB10.St1bBrSparseGate
import all IsaWitness.Chip.GB10.St1bBrReady
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
public import IsaWitness.Std.Cycle.Proof.Sve.TransferReceipt
public import IsaWitness.Std.Cycle.RegistryV2.Sve.FaultWord
import IsaWitness.Std.Cycle.Proof.S3WriteFpSee
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Model.UserView.LocAlg
import Sail.AbstractRealRat

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.St1bBrRegistry.Sparse
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

/-- The successful first byte survives the fault on the next active lane.
The selected program supplies the exception footprint for that same run. -/
public theorem sparse_taken :
    ∃ (q : Query) (s t : State), q.word = 0xe4004000#32 ∧ q.floor = -1 ∧
      (decoder Empty).select q = some st1bBrKey ∧ ∃ e, lookup inventory st1bBrKey = some e ∧
      s.mem.get? 0x20ffe = some 0#8 ∧ t.mem = s.mem.insert 0x20ffe 0xab#8 ∧
      t.mem.get? 0x20ffe = some 0xab#8 ∧ EventsPrefix s t ∧
      dataVATraceV3 (eventDelta s t) = [(some 4094, 1, true)] ∧ t.regs.PSTATE.EL ≠ 0#2 ∧
      ExcTakenDone (takenWrites e.program.writes ++ callWrites e.program.calls ++ [.bInt .SEE]) s t ∧
      ∀ (real : Type) [SailReal real] (pc : Int), (__DecodeA64 (real := real) pc q.word : SailM Unit) s =
        .error (.User (.Error_ExceptionTaken ())) t := by
  let s := start 0x25#16 2047#64
  obtain ⟨u,acc,ur,um,_,hq,go⟩ := decoded_to_store
  obtain ⟨t,old,put,kept,pre,tr,ran⟩ := sparse_decoder
  have sel : (decoder Empty).select query = some st1bBrKey :=
    pattern_first masks_separated row_mem row_active
  obtain ⟨inv0,hb,hm0⟩ := Ld1bRegistry.before_dispatch 0x25#16 2047#64 (some 0xab#2048) (s := s) rfl rfl
  have inv := Ld1bRegistry.inv_setup 0x25#16 2047#64 2095 (some 0xab#2048) ur [.bInt .SEE]
  have ha : u.regs.PSTATE.nRW = 0#1 := inv.1.1.1.1.user.aarch64
  have ram := Ld1bRegistry.ram_setup 0x25#16 2047#64 2095 (some 0xab#2048) ur um
  have mem := Ld1bRegistry.mem_setup 0x25#16 2047#64 2095 (some 0xab#2048) ur
  have high := Cycle.Proof.Sve.higher_el (Cycle.Proof.Sve.store_receipt 0x25#16 0xab#128 8 16
    (Forms.Sve.St1bBr.address (2047,2047)) writeFpOK_SEE ha ram mem inv hq
    ((go Rat 0).symm.trans (ran Rat 0)))
  obtain ⟨k,hk,e,hit,done⟩ := registered_taken query (query_ready 0x25 2047) inv0 hb hm0 Rat 0 (ran Rat 0) high
  have eq := Option.some.inj (hk.symm.trans sel)
  subst k
  exact ⟨query,s,t,rfl,rfl,sel,e,hit,old,put,kept,pre,tr,high,done,ran⟩

end IsaWitness.Chip.GB10.St1bBrRegistry.Sparse
