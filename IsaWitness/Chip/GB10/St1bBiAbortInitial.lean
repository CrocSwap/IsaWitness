/- SPDX-License-Identifier: Apache-2.0 -/
module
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
import all IsaWitness.Chip.GB10.St1bBiFirstFault
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Chip.GB10.St1bRegistryGate
import all IsaWitness.Chip.GB10.St1bFirstGate
import all IsaWitness.Chip.GB10.St1bFirstStore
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
namespace IsaWitness.Chip.GB10.St1bRegistry.First
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve.St1bBi Cycle Cycle.Proof

theorem abort_initial :
    CycleExecReady start ∧ ThisInstrA64 start.regs ∧ MatchesChipFull gb10 start.regs ∧
    DataMemoryBacked start ∧ Mem.Store.MemPremises start ∧ ExecInvW [] start start := by
  have hr : start.regs = Ld1bRegistry.regsAt 1 4096 (-1) (some 0xab) CntbRegistry.start.regs := by
    change start.regs = Register.SEE.set (-1) start.regs
    simp only [Register.SEE,Regs.ref_Int]
    have bank : start.regs.bank_Int.set Bank_Int.SEE (-1) = start.regs.bank_Int := by
      funext k
      by_cases h : k = .SEE
      · subst k
        rfl
      · simp [h]
    rw [bank]
  have inv := Ld1bRegistry.inv_setup 1 4096 (-1) (some 0xab) hr []
  have phase : CycleExecReady start := inv.1.1.1
  have ram := Ld1bRegistry.ram_setup 1 4096 (-1) (some 0xab) hr (by rfl)
  have mem := Ld1bRegistry.mem_setup 1 4096 (-1) (some 0xab) hr
  exact ⟨phase,thisInstrA64_iff.2 rfl,(vheWitnessMatches (-1)).full,ram,mem,inv⟩

end IsaWitness.Chip.GB10.St1bRegistry.First
