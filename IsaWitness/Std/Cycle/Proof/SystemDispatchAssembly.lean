/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.AllStructureExit
public import IsaWitness.Std.Cycle.Proof.SystemUserSysExit
public import IsaWitness.Std.Cycle.Proof.BTypeWriteProjection
open IsaWitness.Std.Release
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}

theorem systemBTypeWrite_exit (H : S3Hyp inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (mem : d.form ∈ systemBTypeWrite) : FormExitFP (cs.prog real d.fields) sX r :=
  BranchFaultForm.exit H reach form args (checkedBTypeWrite _ mem _ (H.invCanon _ _ d.inInv))

/-- The system side of the cycle now depends only on the five dispatch operations. -/
theorem residualExitFP_of_dispatch (H : S3Hyp inv s c acc) (cfg : CfgScope s)
    (ops : ∀ W x, SystemDispatchErrors W x) :
    Boundary.cycleSvcWord s = none → ResidualExitFP real inv s := by
  apply residualExitFP_of_parts H cfg _ ops
  intro f x dr w r d cs reach form args rem
  rcases rem with mark | hint
  · exact systemBTypeWrite_exit H reach form args mark
  · exact systemUserSysExit H reach form args hint

theorem allStructureExit_of_dispatch (H : S3Hyp inv s c acc) (cfg : CfgScope s)
    (noSvc : Boundary.cycleSvcWord s = none)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (ops : d.form ∈ systemSys → SystemDispatchErrors (censusWritesFp d.witness) sX) :
    FormExitFP (cs.prog real d.fields) sX r ∨
      (d.form ∈ formsStructureLoads ∧ ∃ u,
        (cs.prog real d.fields).run r = .error (.User (.Error_ExceptionTaken ())) u ∧
        LaneFault (structureTargets w) (UserView.projRegs r) u ∧
        ((Release.Boundary.entryEsr u).toNat >>> 26) % 64 = 0x24) := by
  exact allStructureExit_of_parts H cfg noSvc reach form args (systemBTypeWrite_exit H reach form args)
    (systemUserSysExit H reach form args) ops

end
end IsaWitness.Std.Cycle.Proof
