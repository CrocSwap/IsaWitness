/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.St1bBiAbortInitial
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

private theorem taken_decode {real : Type} [SailReal real] {s z : State} {w : BitVec 32}
    (phase : CycleExecReady s)
    (bad : (__DecodeA64 (real := real) s.regs._PC.toNat w : SailM Unit) s = .error (.User (.Error_ExceptionTaken ())) z) :
    (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .error (.User (.Error_ExceptionTaken ())) z := by
  have clean : NoSee ((__DecodeA64 (real := real) s.regs._PC.toNat w : SailM Unit) s) := by
    rw [bad]
    trivial
  exact (decodeExecute_eq_of_noSee w s ((cycleExecReady_iff _).1 phase).1.off clean).trans bad

public theorem abort_witness {real : Type} [SailReal real] :
    ∃ (x : Fields) (s u z : State),
      encode x = 0xe400e000#32 ∧ Ready st1bBi s ∧ CycleExecReady s ∧ ThisInstrA64 s.regs ∧
      MatchesChipFull gb10 s.regs ∧ DataMemoryBacked s ∧ Mem.Store.MemPremises s ∧
      ExecInvW [] s s ∧ x.rn.toNat ≠ 31 ∧ (SimdLength.lengthAt s.regs).toNat = 128 ∧
      (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      u.regs = Register.SEE.set st1bBi.seeIndex s.regs ∧ u.mem = s.mem ∧
      (finish x 128).run u = .error (.User (.Error_ExceptionTaken ())) z ∧ St1bBiFault x 128 u z := by
  obtain ⟨phase,latch,mt,ram,mem,inv⟩ := abort_initial
  obtain ⟨z,_,_,_,fault⟩ := fault_decoder
  obtain ⟨u,ur,um,_,route⟩ := to_finish
  have bad := (route real 0).symm.trans (fault real 0)
  have dec := taken_decode (real := real) (w := query.word) phase (fault real start.regs._PC.toNat)
  have ph := Decode.cycleExecReady_sameRegs (t := u) ur (cycleExecReady_see start 2148 phase)
  have regs : u.regs = Register.SEE.set st1bBi.seeIndex start.regs := ur
  refine ⟨fields,start,u,z,encoding,ready,phase,latch,mt,
    ram,mem,inv,by decide +kernel,by decide +kernel,?_,regs,um,bad,?_⟩
  · rw [encoding]
    exact dec
  · exact st1bBi_finish_trace fields 128 u (by rw [ur]; rfl) ph
      (by rw [ur]; exact thisInstrA64_iff.2 rfl) (by rw [ur]; exact (vheWitnessMatches (-1)).full)
      ram mem inv regs um (.inl (by decide +kernel)) z bad

end IsaWitness.Chip.GB10.St1bRegistry.First
