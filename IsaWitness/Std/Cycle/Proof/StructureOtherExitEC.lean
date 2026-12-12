/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.StructureOtherExit
public import IsaWitness.Std.Cycle.Proof.StructureScheduleEC
public import IsaWitness.Std.Cycle.Proof.OtherCheckedExit
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}

theorem structureOtherExitEC (H : S3Hyp inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (hsys : d.form ∉ residualOther) :
    FormExitFP (cs.prog real d.fields) sX r ∨
      (d.form ∈ formsStructureLoads ∧ ∃ u,
        (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u ∧
        LaneFault (structureTargets w) (UserView.projRegs r) u ∧
        ((Release.Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24) := by
  by_cases h : d.form ∈ residualStructureLoads
  · rw [residualStructure_eq] at h
    exact Or.imp_right (fun f => ⟨h,f⟩) (structureFormExitEC H reach form args h)
  · exact Or.inl (otherCheckedExit H reach form args hsys h)

end
end IsaWitness.Std.Cycle.Proof
