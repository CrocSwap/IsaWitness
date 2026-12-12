/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Chip.GB10.SveSparseReadTrace
import IsaWitness.Chip.GB10.Ld1bRegistryFault
public import IsaWitness.Chip.GB10.Ld1bWalkTrace
public import IsaWitness.Chip.GB10.Ld1bBiFirstFault
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Forms.Internal.SeeRetry
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Forms.Sve.Mask.Active
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public import IsaWitness.Chip.GB10.Ld1bBiTakenPost
public import IsaWitness.Chip.GB10.SveSparseLoadTerminal
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
public import IsaWitness.Chip.GB10.Ld1bBiDrawCut
public import IsaWitness.Chip.GB10.Ld1bRegistryMemory
public import IsaWitness.Chip.GB10.SveFirstLoadFault
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body

public import IsaWitness.Chip.GB10.Ld1bRegistryLoad
public import IsaWitness.Chip.GB10.Ld1bRegistryMemory
public import IsaWitness.Chip.GB10.SveFirstLoadFault
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Ld1bBiProgram
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.Leak
namespace IsaWitness.Chip.GB10.Ld1bRegistry
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Bytes
open Sail.ConcurrencyInterfaceV1 IsaWitness.Chip

/-- The first active read succeeds. The next active lane crosses into
the missing page and aborts before the last active lane can run. -/
public theorem partial_trace :
    let s := start 0x25#16 4094#64
    let addr := Ld1bBi.address 0 16 4094#64
    (decoder Empty).select query = some ld1bBiKey ∧ query.word = 0xa400a000#32 ∧
    ((List.range' 0 16).filter fun j : Nat => Mask.active 0x25#16 8 j) = [0,2,5] ∧
    ∃ (u before t : State) (acc : AccessDescriptor) (d v : BitVec 8) (src : BitVec 128),
      u.regs = (dispatched 0x25 4094).regs ∧ u.mem = s.mem ∧
      (load 0x25#16 0 16 addr acc d src).run u = .error (.User (.Error_ExceptionTaken ())) t ∧
      Completed (fun i => Mem_read (addr i) 1 acc) [0] u before ∧
      Mem_read 4094#64 1 acc u = .ok v before ∧ s.mem.get? 0x20ffe = some v ∧
      before.regs = u.regs ∧ Mem_read 4096#64 1 acc before = .error (.User (.Error_ExceptionTaken ())) t ∧
      SveAbortTrace 4096#64 acc u.regs t ∧ Ld1bLaneAbort 0x25#16 0 16 addr acc u.regs t ∧
      t.mem = s.mem ∧ dataVATraceV3 (eventDelta s t) = [(some 4094,1,false)] ∧
      ∀ (real : Type) [SailReal real],
        (__DecodeExecute (real := real) .__A64 query.word : SailM Unit) s =
          .error (.User (.Error_ExceptionTaken ())) t := by
  intro s addr
  obtain ⟨u,acc,d,src,hr,hm,he,hq,go⟩ := decoded_to_load 0x25#16 4094#64 (by decide +kernel)
  have ha : u.regs.PSTATE.nRW = 0#1 := by rw [hr]; rfl
  obtain ⟨phase,enc,matched,_⟩ := transfer_ready 0x25 4094
  have a2 : addr 2 = 4096#64 := by decide +kernel
  obtain ⟨v,before,t,ok,phys,regs,prior,fail,trace,bad,kept,events⟩ :=
    sve_sparse_read_trace (same_cfg _ _ hr) hm ha (ram _ _ hr hm) (mem _ _ hr) (inv _ _ hr []) hq
      addr (by decide +kernel) a2 0 d src
      (by rw [hr]; exact thisInstrA64_iff.2 (thisInstrA64_iff.1 enc)) (by rw [hr]; exact matched)
  refine ⟨registered_sparse_fault.1,rfl,by decide +kernel,u,before,t,acc,d,v,src,hr,hm,bad,prior,
    ok,by rw [← show u.mem = s.mem from hm]; exact phys,regs,fail,trace,⟨2,before,by decide,by decide,by decide,regs,fail,trace⟩,
    kept.trans hm,?_,?_⟩
  · unfold eventDelta at events ⊢
    rw [he] at events
    exact events
  · intro real _
    have dec := (go real s.regs._PC.toNat).trans bad
    have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat query.word : SailM Unit) s) := by
      rw [dec]
      rfl
    exact (decodeExecute_eq_of_noSee query.word s ((cycleExecReady_iff s).1 phase).1.off clean).trans dec

end IsaWitness.Chip.GB10.Ld1bRegistry
