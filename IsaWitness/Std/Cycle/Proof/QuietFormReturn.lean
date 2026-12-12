module
public import IsaWitness.Std.Cycle.Proof.ReturnsOfNil
public import IsaWitness.Std.Cycle.Proof.S3DrawsInventoryFree
public import IsaWitness.Std.Cycle.Proof.S3HypDefs
import all IsaWitness.Std.Cycle.Proof.S3HypDefs
import all IsaWitness.Std.Cycle.Proof.ErrorQuiet
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Base.Inventory.Defs
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (calls : d.witness.effects.calls = []) (raises : d.witness.effects.raises = false)
include H calls raises

theorem quietForm_return (hc : cs ∈ d.witness.spec.cases) : (cs.prog real d.fields).Returns := by
  have h := d.witness.effects.calls_ok cs hc real d.fields
  rw [calls] at h
  exact Prog.returns_of_nil h (Prog.raises_nil_of_noRaise (d.witness.effects.raises_ok raises cs hc real d.fields))
    (S3PartTakenCensusV2.drawsSafe_fullInventory_free _ _ (H.invCanon _ _ d.inInv) real cs hc d.fields)

theorem quietForm_no_error {w : BitVec 32} {x u : State} (form : ExecForm real inv w x u d cs)
    (e : Sail.Error exception) (t : State) : (cs.prog real d.fields).run u ≠ .error e t := by
  obtain ⟨_, eq⟩ := quietForm_return (real := real) H (d := d) calls raises form.1 u
  rw [eq]
  intro bad
  cases bad

end
end IsaWitness.Std.Cycle.Proof
