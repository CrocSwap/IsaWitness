/- SPDX-License-Identifier: Apache-2.0 -/
module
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

/-- In the backed page-table fixture, the only active lane of LD1B [X0]
reads VA 4096. The missing page produces a data abort at the decoder state. -/
public theorem abort_witness :
    let s := start 1#16 4096#64
    (decoder Empty).select query = some ld1bBiKey ∧ query.word = 0xa400a000#32 ∧
    ∃ (u t before : State) (acc : AccessDescriptor) (d : BitVec 8) (src : BitVec 128),
      DataMemoryBacked u ∧ u.regs = (dispatched 1 4096).regs ∧ u.mem = s.mem ∧
      Mask.active 1#16 8 0 = true ∧
      (load 1#16 0 16 (Ld1bBi.address 0 16 4096#64) acc d src).run u =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      Ld1bLaneAbort 1#16 0 16 (Ld1bBi.address 0 16 4096#64) acc u.regs t ∧
      before.regs = u.regs ∧ Mem_read 4096#64 1 acc before = .error (.User (.Error_ExceptionTaken ())) t ∧
      SveAbortTrace 4096#64 acc u.regs t ∧ t.mem = s.mem ∧
      ∀ (real : Type) [SailReal real],
        (__DecodeExecute (real := real) .__A64 query.word : SailM Unit) s =
          .error (.User (.Error_ExceptionTaken ())) t := by
  intro s
  obtain ⟨u, acc, d, src, hr, hm, he, hq, go⟩ := decoded_to_load 1#16 4096#64 (by decide)
  have ha : u.regs.PSTATE.nRW = 0#1 := by rw [hr]; rfl
  obtain ⟨t, bad, kept, pre, tr⟩ := first_load_preserved (same_cfg _ _ hr) hm ha (ram _ _ hr hm) (mem _ _ hr)
    (inv _ _ hr []) hq (Forms.Sve.Ld1bBi.address 0 16 4096#64) (by decide) 0 d src
  obtain ⟨phase,enc,matched,_⟩ := transfer_ready 1 4096
  have back := ram _ _ hr hm
  rcases ld1b_walk_trace 1#16 0 d src 16 (Ld1bBi.address 0 16 4096#64)
      witFp ha back (mem _ _ hr) (inv _ _ hr []) hq
      (by rw [hr]; exact thisInstrA64_iff.2 (thisInstrA64_iff.1 enc))
      (by rw [hr]; exact matched) with ⟨_,_,ok,_⟩ | ⟨z,failed,lane⟩
  · cases bad.symm.trans ok
  cases bad.symm.trans failed
  obtain ⟨j,before,_,hi,active,regs,read,trace⟩ := lane
  have only : ∀ i : Fin 16, Mask.active 1#16 8 i.val = true → i.val = 0 := by decide +kernel
  have zero : j = 0 := only ⟨j,hi⟩ active
  subst j
  have addr : Ld1bBi.address 0 16 4096#64 (↑(0 : Nat) : Int) = 4096#64 := by decide
  refine ⟨registered_first_fault.1,rfl,u,t,before,acc,d,src,back,hr,hm,active,bad,
    ⟨0,before,Nat.le_refl _,hi,active,regs,read,trace⟩,regs,?_,?_,kept.trans hm,?_⟩
  · rw [addr] at read; exact read
  · rw [addr] at trace; exact trace
  · intro real _
    have dec := (go real s.regs._PC.toNat).trans bad
    have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat query.word : SailM Unit) s) := by
      rw [dec]
      rfl
    exact (decodeExecute_eq_of_noSee query.word s ((cycleExecReady_iff s).1 phase).1.off clean).trans dec

end IsaWitness.Chip.GB10.Ld1bRegistry
