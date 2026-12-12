/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.SystemDispatchExit
public import IsaWitness.Std.Cycle.Proof.SystemCensus
public import IsaWitness.Std.Cycle.Proof.StructureEntryCycle
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- The 41 system forms on a cycle with no observed SVC. The two remaining
small families and five primitive dispatches are explicit arguments. -/
theorem systemOtherExit_of_parts (H : S3Hyp inv s c acc) (cfg : CfgScope s)
    (noSvc : Boundary.cycleSvcWord s = none)
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (mem : d.form ∈ residualOther)
    (btype : d.form ∈ systemBTypeWrite → FormExitFP (cs.prog real d.fields) x r)
    (hints : d.form ∈ systemUserSys → FormExitFP (cs.prog real d.fields) x r)
    (ops : d.form ∈ systemSys → SystemDispatchErrors (censusWritesFp d.witness) x) :
    FormExitFP (cs.prog real d.fields) x r := by
  rcases residualOther_split _ mem with normal | hint | op | svc | timed
  · rcases systemCensusCandidates_split _ normal with covered | mark
    · exact CensusFaultForm.exit H reach form args
        (checkedSystemCensus _ covered _ (H.invCanon _ _ d.inInv))
    · exact btype mark
  · exact hints hint
  · exact (systemDispatch_exit H reach form args op cfg (ops op)).fp
  · cases noSvc.symm.trans (systemSupervisor_observed H reach form svc)
  · exact systemTimedWait_exit H reach form args timed

theorem residualExitFP_of_parts (H : S3Hyp inv s c acc) (cfg : CfgScope s)
    (remaining : ∀ f x dr w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s f x dr w → ExecForm real inv w x r d cs →
      (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True) →
      d.form ∈ systemBTypeWrite ∨ d.form ∈ systemUserSys → FormExitFP (cs.prog real d.fields) x r)
    (ops : ∀ W x, SystemDispatchErrors W x) :
    Boundary.cycleSvcWord s = none → ResidualExitFP real inv s := by
  intro noSvc f x dr w r d cs reach form args mem
  have rem := remaining f x dr w r d cs reach form args
  exact systemOtherExit_of_parts H cfg noSvc reach form args mem
    (fun h => rem (.inl h)) (fun h => rem (.inr h)) (fun _ => ops _ _)

end
end IsaWitness.Std.Cycle.Proof
