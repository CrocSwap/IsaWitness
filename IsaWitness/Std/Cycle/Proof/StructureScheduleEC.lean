/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureSchedule
public import IsaWitness.Std.Cycle.Proof.CheckedSinglesEC
public import IsaWitness.Std.Cycle.Proof.CheckedMultiplesEC
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.LdstKit IsaWitness.Std.Forms.SimdStructure
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

theorem checkedStructureLoadsEC : CheckedStructureEC formsStructureLoads :=
  CheckedStructureEC.append checkedStructureSinglesEC checkedStructureMultiplesEC

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}

theorem structureFormExitEC (H : S3Hyp inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (mem : d.form ∈ formsStructureLoads) :
    StructureExitEC (structureTargets w) (cs.prog real d.fields) sX r :=
  StructureFaultFormEC.exit H reach form args (checkedStructureLoadsEC _ mem _ (H.invCanon _ _ d.inInv))

end
end IsaWitness.Std.Cycle.Proof
