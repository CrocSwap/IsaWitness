/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Tools.FootprintProjection
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Cycle.Interface.S3.CensusDefs

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Debug.Off.QuietEdscr
set_option maxRecDepth 100000

/-- `EDSCR` and `MDCCSR_EL0` (the registers `edscrB` reads). -/
def edOut (s : State) := (s.regs.bank_BitVec_32 ._EDSCR, s.regs.bank_BitVec_64 .MDCCSR_EL0)

/-- The registers `Debug.Off` reads (the content of `Step.DebugOffAgree.debugOffLocs`, built
here from the Cycle interface `branchReads`). -/
def offLocs : List Loc :=
  IsaWitness.Std.Cycle.Proof.S3Narrow.branchReads ++
    [.bBitVec_64 .MDSCR_EL1, .bBitVec_64 .OSECCR_EL1, .bBitVec_32 .EDECR,
      .bBool .SPESampleInFlight, .pstate .EL]

/-- The `offLocs` registers, each copied into `default`. -/
def offOut (s : State) : List Regs := offLocs.map (fun l => l.copy s.regs default)

/-- Memory, tags and events. -/
def mteOut (s : State) := (s.mem, s.tags, s.events)

section
set_option maxHeartbeats 8000000
source_projection_frame pmu_ed : fun (ev : BitVec 16) => PMUEvent ev using edOut
source_projection_frame spePre_ed : fun (u : Unit) => SPEPreExecution u using edOut
source_projection_frame pmu_off : fun (ev : BitVec 16) => PMUEvent ev using offOut
source_projection_frame pmu_mte : fun (ev : BitVec 16) => PMUEvent ev using mteOut
end

end IsaWitness.Std.Debug.Off.QuietEdscr
