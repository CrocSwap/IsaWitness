/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.St1bBiSparseFault
import all IsaWitness.Chip.GB10.St1bPartialPair
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Chip.GB10.St1bBiAbortWitness
public import IsaWitness.Chip.GB10.SveFirstStoreTerminal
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
public import IsaWitness.Chip.GB10.St1bBiAbortTrace
import all IsaWitness.Chip.GB10.St1bRegistryFault
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Chip.GB10.St1bRegistryGate
import all IsaWitness.Chip.GB10.St1bRegistryStore

import all IsaWitness.Chip.GB10.SveFirstStoreFault
import all IsaWitness.Std.UserView.Frame.Internal.SeeScope
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Kit.Translate.Internal.View
public import IsaWitness.Chip.GB10.Ld1bRegistryMemory
public import IsaWitness.Chip.GB10.SveSparseRuns
import all IsaWitness.Chip.GB10.SveSparseRuns
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.St1bBiProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak
namespace IsaWitness.Chip.GB10.St1bRegistry
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve.St1bBi Cycle Cycle.Proof

open Forms.Sve.Bytes Sail.ConcurrencyInterfaceV1

/-- The sparse store keeps the lane-zero byte while taking the lane-two
data abort. All observations refer to the same decoder execution. -/
public theorem st1bBi_partial_trace {real : Type} [SailReal real] :
    ∃ (x : Fields) (s u v mid z : State) (seed : AccessDescriptor),
      let acc := Mem.accSVEV2 .MemOp_STORE false true true seed v.regs
      encode x = 0xe400e000#32 ∧ s.regs._P[0] = 0x25#256 ∧ s.regs.gpr[0] = 4094#64 ∧
      (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      u.regs = Register.SEE.set st1bBi.seeIndex s.regs ∧ u.mem = s.mem ∧
      (finish x 128).run u = .error (.User (.Error_ExceptionTaken ())) z ∧ St1bBiFault x 128 u z ∧
      v.regs = u.regs ∧ v.mem = u.mem ∧ v.events = u.events ∧
      (store 0x25#16 0xab#128 8 16 (address 0 16 4094#64) acc).run v =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set 4094#64 1 acc 0xab#8 v = .ok () mid ∧
      Completed (fun j : Nat => Mem_set (address 0 16 4094#64 j) 1 acc (lowByte 0xab#128 8 j)) [0] v mid ∧
      Mem_set 4096#64 1 acc 0#8 mid = .error (.User (.Error_ExceptionTaken ())) z ∧
      SveAbortTrace 4096#64 acc v.regs z ∧
      s.mem.get? 0x20ffe = some 0#8 ∧ z.mem = s.mem.insert 0x20ffe 0xab#8 ∧
      z.mem = mid.mem ∧ z.mem.get? 0x20ffe = some 0xab#8 ∧
      dataVATraceV3 (eventDelta s z) = [(some 4094,1,true)] := by
  obtain ⟨u,z,old,put,kept,tr,enc,_,_,_,_,_,_,_,_,_,dec,ur,um,bad,fault⟩ := sparse_fault (real := real)
  obtain ⟨_,v,seed,vr,vm,ve,walk,_⟩ := show St1bBiFault fields 128 u z from fault
  have regs : v.regs = Ld1bRegistry.regsAt 0x25 4094 2148 (some 0xab) CntbRegistry.start.regs := vr.trans ur
  have hm : v.mem = CntbRegistry.start.mem := vm.trans um
  have cfg (va : BitVec 64) : Translate.cfgAt v va = Translate.cfgAt S3StoreOkSat.s1 va :=
    (Ld1bRegistry.cfg_setup 0x25 4094 2148 (some 0xab) regs va).trans (CntbRegistry.same_cfg va)
  have ram := Ld1bRegistry.ram_setup 0x25 4094 2148 (some 0xab) regs hm
  have mem := Ld1bRegistry.mem_setup 0x25 4094 2148 (some 0xab) regs
  have inv := Ld1bRegistry.inv_setup 0x25 4094 2148 (some 0xab) regs []
  let acc := Mem.accSVEV2 .MemOp_STORE false true true seed v.regs
  have walked : (store 0x25#16 0xab#128 8 16 (address 0 16 4094#64) acc).run v =
      .error (.User (.Error_ExceptionTaken ())) z := by
    rw [← vr] at walk
    unfold acc
    rw [regs] at walk ⊢
    exact walk
  obtain ⟨mid,ok,_,same,done,err,receipt⟩ := st1b_partial_pair cfg hm (by rw [regs]; rfl) ram mem inv
    (sveByteWriteQ_accSVEV2 v false true true seed) (by rw [regs]; exact thisInstrA64_iff.2 rfl)
    (by rw [regs]; exact (vheWitnessMatches (-1)).full) (address 0 16 4094#64) (by decide) (by decide) z walked
  exact ⟨fields,start,u,v,mid,z,seed,enc,by decide +kernel,by decide +kernel,dec,ur,um,bad,fault,
    vr,vm,ve,walked,ok,done,err,receipt,old,put,same,kept,tr⟩

end IsaWitness.Chip.GB10.St1bRegistry
