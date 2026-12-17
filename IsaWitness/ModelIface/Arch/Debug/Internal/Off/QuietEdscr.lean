/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Tools.FootprintProjection
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Step.Export.DebugOffAgree

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Debug.Off.QuietEdscr
set_option maxRecDepth 100000

/-- `EDSCR` and `MDCCSR_EL0` (the registers `edscrB` reads). -/
def edOut (s : State) := (s.regs.bank_BitVec_32 ._EDSCR, s.regs.bank_BitVec_64 .MDCCSR_EL0)

/-- The registers `Debug.Off` reads (`debugOffLocs`), each copied into `default`. -/
def offOut (s : State) : List Regs :=
  IsaWitness.ModelIface.Step.DebugOffAgree.debugOffLocs.map (fun l => l.copy s.regs default)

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
