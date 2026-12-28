/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Release.SvcOnly.Every
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.ModelIface.Step.Export.UserSvcObserver
public import IsaWitness.Release.Export.SvcCycle

/-! # Only `svc` enters with exception class 21

`SvcCycle` proves one direction: a cycle that fetches an `svc` word enters with class 21. This is the other
direction, for one cycle of `__TopLevel` from EL0, not for a run. It asks for four premises on the state at the
start: `S3HypFullG`, `CfgScope`, `WitnessedRetry` (`Faults.fullRetry` gives it for the full inventory) and
`S3RunScope`. They limit it to the instructions of the inventory. After an interrupt the syndrome register still
holds an old value, so the theorem asks for the synchronous vector: bits 8:7 of the entry address are 0. -/

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
set_option autoImplicit false
namespace IsaWitness.Release.Export.SvcOnly

/-- A synchronous entry from EL0 with class 21 comes from an `svc` word. -/
theorem svcWord_of_class21 (real : Type) [SailReal real] [SailReal.Laws real]
    (inv : InventoryWitnesses) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (H : S3HypFullG fullInventory inv s c acc) (cfg : CfgScope s) (retry : WitnessedRetry inv s c acc)
    (scope : S3RunScope real @LandScopeQ357S inv s)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) (upper : t.regs.PSTATE.EL ≠ 0#2)
    (sync : t.regs._PC.extractLsb' 7 2 = 0#2) (class21 : ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21) :
    Boundary.cycleSvcWord s ≠ none :=
  every real inv s t c acc H cfg retry scope (fun _ _ => trivial) run upper sync class21

end IsaWitness.Release.Export.SvcOnly
