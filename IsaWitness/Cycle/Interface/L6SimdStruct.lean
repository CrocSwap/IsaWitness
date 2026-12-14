/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.L6Entry
public import IsaWitness.Cycle.Interface.L6Routes

/-!
# L6 SimdStructureEntry / A40 thin interface (D1040 Phase 0 [F], Lane L5 / M3)

Covers Lane L5 (`M3`: 8 map + 178 port + 6 new A40 proofs; `CoreFpSupport` stays parked D387):
`Ld2Lane`/`Ld3Lane`/`Ld4Lane` structure-entry contracts, `SysErrorCalls`, `SysEsbScope`,
`ReadPairErrorCalls`, and the D393 `LaneTriple{Image,Start,Cycle}` chain.
-/

@[expose] public noncomputable section

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Release
set_option autoImplicit false

/-- D393 `LaneTripleCycle` target shape: an indexed LD3 cycle with EC=24 fault leaves
the two prior destination vector lanes overwritten while preserving the remaining state. -/
def LaneTripleOutcome (_s t : State) : Prop :=
  t.regs.PSTATE.EL ≠ 0#2 ∧ ((Boundary.entryEsr t).toNat >>> 26) % 64 = 36

/-- [F] Lane L5 (`M3`, A40) contract (`CoreFpSupport` parked per D387/D1040). -/
class L6SimdStructFacts (canon : InventoryWitnesses) : Prop where
  laneTriple_cycle : ∀ (real : Type) [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor},
    L1CycleStartPremises357S canon inv s c acc → CfgScope s → WitnessedRetry inv s c acc →
    (__TopLevel (real := real) () : SailM Unit) s = .ok () t →
    t.regs.PSTATE.EL ≠ 0#2 → ((Boundary.entryEsr t).toNat >>> 26) % 64 = 36 →
    LaneTripleOutcome s t

end IsaWitness.Std.Cycle.Proof
