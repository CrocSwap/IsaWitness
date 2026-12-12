/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.SystemOtherExit
public import IsaWitness.Std.Cycle.Proof.StructureScheduleEC
public import IsaWitness.Std.Cycle.Proof.OtherCheckedExit
open IsaWitness.Std.Release
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- All decoded forms share one conclusion, including SEE retries.
The hypotheses mention just the remaining system operations. -/
theorem allStructureExit_of_parts (H : S3Hyp inv s c acc) (cfg : CfgScope s)
    (noSvc : Boundary.cycleSvcWord s = none)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (btype : d.form ∈ systemBTypeWrite → FormExitFP (cs.prog real d.fields) sX r)
    (hints : d.form ∈ systemUserSys → FormExitFP (cs.prog real d.fields) sX r)
    (ops : d.form ∈ systemSys → SystemDispatchErrors (censusWritesFp d.witness) sX) :
    FormExitFP (cs.prog real d.fields) sX r ∨
      (d.form ∈ formsStructureLoads ∧ ∃ u,
        (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u ∧
        LaneFault (structureTargets w) (UserView.projRegs r) u ∧
        ((Release.Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24) := by
  by_cases mem : d.form ∈ residualOther
  · exact .inl (systemOtherExit_of_parts H cfg noSvc reach form args mem btype hints ops)
  · exact structureOtherExitEC H reach form args mem

end
end IsaWitness.Std.Cycle.Proof
