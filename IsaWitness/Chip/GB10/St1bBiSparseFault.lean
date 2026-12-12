/- SPDX-License-Identifier: Apache-2.0 -/
module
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

theorem partial_initial :
    CycleExecReady start ∧ ThisInstrA64 start.regs ∧ MatchesChipFull gb10 start.regs ∧
    DataMemoryBacked start ∧ Mem.Store.MemPremises start ∧ ExecInvW [] start start := by
  have hr : start.regs = Ld1bRegistry.regsAt 0x25 4094 (-1) (some 0xab) CntbRegistry.start.regs := by
    change start.regs = Register.SEE.set (-1) start.regs
    simp only [Register.SEE,Regs.ref_Int]
    have bank : start.regs.bank_Int.set Bank_Int.SEE (-1) = start.regs.bank_Int := by
      funext k
      by_cases h : k = .SEE
      · subst k
        rfl
      · simp [h]
    rw [bank]
  have inv := Ld1bRegistry.inv_setup 0x25 4094 (-1) (some 0xab) hr []
  have phase : CycleExecReady start := inv.1.1.1
  have ram := Ld1bRegistry.ram_setup 0x25 4094 (-1) (some 0xab) hr (by rfl)
  have mem := Ld1bRegistry.mem_setup 0x25 4094 (-1) (some 0xab) hr
  exact ⟨phase,thisInstrA64_iff.2 rfl,(vheWitnessMatches (-1)).full,ram,mem,inv⟩

private theorem sparse_fault {real : Type} [SailReal real] :
    ∃ (u z : State),
      let x := fields
      let s := start
      s.mem.get? 0x20ffe = some 0#8 ∧ z.mem = s.mem.insert 0x20ffe 0xab#8 ∧
      z.mem.get? 0x20ffe = some 0xab#8 ∧ dataVATraceV3 (eventDelta s z) = [(some 4094,1,true)] ∧
      encode x = 0xe400e000#32 ∧ Ready st1bBi s ∧ CycleExecReady s ∧ ThisInstrA64 s.regs ∧
      MatchesChipFull gb10 s.regs ∧ DataMemoryBacked s ∧ Mem.Store.MemPremises s ∧
      ExecInvW [] s s ∧ x.rn.toNat ≠ 31 ∧ (SimdLength.lengthAt s.regs).toNat = 128 ∧
      (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      u.regs = Register.SEE.set st1bBi.seeIndex s.regs ∧ u.mem = s.mem ∧
      (finish x 128).run u = .error (.User (.Error_ExceptionTaken ())) z ∧ St1bBiFault x 128 u z := by
  obtain ⟨phase,latch,mt,ram,mem,inv⟩ := partial_initial
  obtain ⟨z,old,put,kept,pre,tr,fault⟩ := sparse_decoder
  obtain ⟨u,ur,um,_,route⟩ := to_finish
  have bad := (route real 0).symm.trans (fault real 0)
  have dec := First.taken_decode (real := real) (w := query.word) phase (fault real start.regs._PC.toNat)
  have ph := Decode.cycleExecReady_sameRegs (t := u) ur (cycleExecReady_see start 2148 phase)
  have regs : u.regs = Register.SEE.set st1bBi.seeIndex start.regs := ur
  refine ⟨u,z,old,put,kept,tr,encoding,ready,phase,latch,mt,
    ram,mem,inv,by decide +kernel,by decide +kernel,?_,regs,um,bad,?_⟩
  · rw [encoding]
    exact dec
  · exact st1bBi_finish_trace fields 128 u (by rw [ur]; rfl) ph
      (by rw [ur]; exact thisInstrA64_iff.2 rfl) (by rw [ur]; exact (vheWitnessMatches (-1)).full)
      ram mem inv regs um (.inl (by decide +kernel)) z bad

end IsaWitness.Chip.GB10.St1bRegistry
