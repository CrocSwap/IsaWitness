/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceEsr
public import IsaWitness.Chip.GB10.SveAbortEndSyndrome
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.SveDataEsr
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The taken epilogue preserves the complete reported ESR. -/
public theorem sve_end_esr {t final : State} (ep : CycleEpilogueReady t)
    (branch : t.regs.__BranchTaken = true) (done : userEnd t = .ok () final) :
    Release.Boundary.entryEsr final = Release.Boundary.entryEsr t := by
  unfold Release.Boundary.entryEsr
  rw [(sve_taken_end ep branch done).2.1,sve_taken_bank ep branch done]

public theorem sve_trace_end_esr {va : BitVec 64} {a : AccessDescriptor} {s t final : State}
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (trace : SveAbortTrace va a s.regs t)
    (ep : CycleEpilogueReady t) (branch : t.regs.__BranchTaken = true)
    (done : userEnd t = .ok () final) :
    ((Release.Boundary.entryEsr final).toNat >>> 26) % 64 = 0x24 ∧
    ∃ (before : State) (rec : ExceptionRecord),
      before.regs = s.regs ∧ rec.exceptype = .Exception_DataAbort ∧
      Iesb.Receipt Iesb.entrySub final.regs.PSTATE.EL rec s.regs._PC 0 before t ∧
      (Release.Boundary.entryEsr final).getLsbD 6 = rec.syndrome.getLsbD 6 := by
  rw [sve_end_esr ep branch done,(sve_taken_end ep branch done).2.1]
  exact sve_trace_esr phase latch trace

end IsaWitness.Chip.GB10
