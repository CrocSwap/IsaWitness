/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrExactQuery
public import IsaWitness.Chip.GB10.St1bBrSparseRelease
public import IsaWitness.Chip.GB10.SveNextStoreTerminal
import all IsaWitness.Chip.GB10.SveCntdTerminal
import all IsaWitness.Chip.GB10.SveCrossMapping
import all IsaWitness.Chip.GB10.SveCrossFaultSat
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Forms.Sve.Bytes.TransferFault
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Chip.GB10.St1bBrReady
import all IsaWitness.Chip.GB10.SveStoreFaultSat
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Chip.GB10.SveSparseRuns
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryMemory
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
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
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
open Forms.Sve Forms.Sve.Bytes Forms.Sve.St1bBr RegistryV2 RegistryV2.Sve SimdLength
set_option maxRecDepth 18000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1800000
set_option autoImplicit false

namespace Sparse
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak

/-- The first selected lane faults at the next page. The remaining active
indices are unrestricted. The byte walk leaves memory unchanged. -/
public theorem first_abort (m : BitVec 16) (b : BitVec 64) (i : Nat) (tail : List Nat)
    (lanes : ((List.range' 0 16).filter fun (j : Nat) => Mask.active m (8 : Nat) j) = i :: tail)
    (addr : address (b,b) i = 4096#64)
    (u : State) (seed : AccessDescriptor)
    (hr : u.regs = Ld1bRegistry.regsAt m b 2095 (some 0xab) CntbRegistry.start.regs)
    (hm : u.mem = (start m b).mem) :
    let walk := Bytes.store m 0xab#128 8 16 (address (b,b))
      (Mem.accSVEV2 .MemOp_STORE false true true seed u.regs)
    (DecoderOutcome walk.run u ∧ CntdTerminal walk.run u) ∧
    ∃ t, walk.run u = .error (.User (.Error_ExceptionTaken ())) t ∧ t.mem = u.mem ∧ EventsPrefix u t ∧ dataVATraceV3 (eventDelta u t) = [] := by
  have cfg (va : BitVec 64) : cfgAt u va = cfgAt s1 va :=
    (Ld1bRegistry.cfg_setup m b 2095 (some 0xab) hr va).trans (CntbRegistry.same_cfg va)
  have ha : u.regs.PSTATE.nRW = 0#1 := by rw [hr]; rfl
  have ram := Ld1bRegistry.ram_setup m b 2095 (some 0xab) hr hm
  have mem := Ld1bRegistry.mem_setup m b 2095 (some 0xab) hr
  have inv := Ld1bRegistry.inv_setup m b 2095 (some 0xab) hr []
  have hq := sveByteWriteQ_accSVEV2 u false true true seed
  obtain ⟨_, _, regime⟩ := sparse_controls cfg hm
  have c0 : cfgAt u 4096#64 = some wCfg :=
    (cfg _).trans ((cfgAt_sameVARange s1 4096#64 0#64 (by decide)).trans cfg_eq)
  have badMap : (translate wCfg (memOf u) wrAccess 4096#64).alts.all
      (fun a => match a.outcome, a.update with | .fault .., none => true | _, _ => false) = true := by
    have me : memOf u = memOf (st false) := by unfold memOf; rw [hm]; rfl
    rw [me,memOf_st]
    decide +kernel
  have enc : ThisInstrA64 u.regs := by rw [hr]; exact thisInstrA64_iff.2 rfl
  have mt : IsaWitness.Chip.MatchesChipFull gb10 u.regs := by rw [hr]; exact (vheWitnessMatches (-1)).full
  obtain ⟨t,bad,epi,keeps⟩ := sve_next_store_terminal ram mem ha inv hq c0 regime
    (lowByte 0xab#128 8 i) badMap inv.1.1.1 enc mt
  obtain ⟨z,other,pre,silent,kept⟩ := next_store ram mem ha inv hq c0 regime (lowByte 0xab#128 8 i) badMap
  rw [bad] at other
  cases other
  intro walk
  have ran : walk.run u = .error (.User (.Error_ExceptionTaken ())) t := by
    rw [← addr] at bad
    apply (store_fault ..).mpr
    exact ⟨[],i,tail,u,lanes,.nil _,bad⟩
  refine ⟨⟨cycleDecodeOutcome_of_taken ran epi,terminalUser ran rfl ?_⟩,t,ran,kept,pre,silent⟩
  intro _
  rw [ran]
  exact keeps

end Sparse
end IsaWitness.Chip.GB10.St1bBrRegistry
