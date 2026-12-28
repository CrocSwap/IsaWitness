/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvcCycle
/-! The statement as the proof uses it. `Export/SvcOnly.lean` states the theorem in full. -/

@[expose] public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
set_option autoImplicit false
namespace IsaWitness.Release.Export.SvcOnly

/-- A synchronous entry from EL0 with class 21 comes from an `svc` word, if the fetched word is one of `words`. -/
def Class21EntryIsSvc (real : Type) [SailReal real] (words : BitVec 32 → Prop) : Prop :=
  ∀ (inv : InventoryWitnesses) (s t : State) (c : Translate.Cfg) (acc : AccessDescriptor),
    S3HypFullG fullInventory inv s c acc → CfgScope s → WitnessedRetry inv s c acc →
    S3RunScope real @LandScopeQ357S inv s →
    (∀ w, Exception.SvcDecode.cycleA64Word s = some w → words w) →
    (__TopLevel (real := real) () : SailM Unit) s = .ok () t → t.regs.PSTATE.EL ≠ 0#2 →
    t.regs._PC.extractLsb' 7 2 = 0#2 → ((Boundary.entryEsr t).toNat >>> 26) % 64 = 21 →
    Boundary.cycleSvcWord s ≠ none

/-- Every instruction. -/
def Every (real : Type) [SailReal real] : Prop := Class21EntryIsSvc real fun _ => True

end IsaWitness.Release.Export.SvcOnly
