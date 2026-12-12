/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbTrapSat
public import IsaWitness.Std.Cycle.RegistryV2.Sve.FaultWord
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import Sail.AbstractRealRat

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace IsaWitness.Chip.GB10.CntbRegistry
set_option autoImplicit false

/-- A mapped instance of the signed exception result on the very same
word that counts sixteen bytes with access enabled. -/
public theorem registered_trap :
    ∃ s t : State, (∀ p ∈ patterns, p.active query.word query.floor → Ready p.descriptor s) ∧
      ExecInv s s ∧ DataMemoryBacked s ∧ Mem.Store.MemPremises s ∧ t.regs.PSTATE.EL = 3#2 ∧
      (∀ (real : Type) [SailReal real] (pc : Int), (__DecodeA64 (real := real) pc query.word : SailM Unit) s =
        .error (.User (.Error_ExceptionTaken ())) t) ∧
      ∃ k, (decoder Empty).select query = some k ∧ ∃ e, lookup inventory k = some e ∧
        ExcTakenDone (Cycle.takenWrites e.program.writes ++ callWrites e.program.calls ++ [.bInt .SEE]) s t := by
  obtain ⟨s,t,hq,hi,hb,hm,hel,hr⟩ := trapped
  exact ⟨s,t,hq,hi,hb,hm,hel,hr,registered_taken query hq hi hb hm Rat 0 (hr Rat 0)
    (by rw [hel]; decide)⟩

end IsaWitness.Chip.GB10.CntbRegistry
