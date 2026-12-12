/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveDataEsr
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Project the syndrome from the very entry recorded by the byte walk. -/
public theorem sve_trace_esr {va : BitVec 64} {a : AccessDescriptor} {s t : State}
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (trace : SveAbortTrace va a s.regs t) :
    ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
    ∃ (before : State) (rec : ExceptionRecord),
      before.regs = s.regs ∧ rec.exceptype = .Exception_DataAbort ∧
      Iesb.Receipt Iesb.entrySub t.regs.PSTATE.EL rec s.regs._PC 0 before t ∧
      (Release.Boundary.entryEsr t).getLsbD 6 = rec.syndrome.getLsbD 6 := by
  obtain ⟨_,_,hook,before,rec,el,_,_,_,_,same,log,kind,levels,_,target,receipt⟩ := trace
  have regs : before.regs = s.regs := by cases log; exact same
  have ready := Decode.cycleExecReady_sameRegs regs phase
  obtain ⟨ec,bit⟩ := sve_data_esr receipt levels ((cycleExecReady_iff _).1 ready).1.user
    (regs.symm ▸ latch) kind
  exact ⟨ec,before,rec,regs,kind,target.symm ▸ receipt,bit⟩

end IsaWitness.Chip.GB10
