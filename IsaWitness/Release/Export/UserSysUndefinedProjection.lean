/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.UserSysAccessProjection
public import IsaWitness.Cycle.Interface.Outcome
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.S3V2Wiring
import IsaWitness.ModelIface.Step.Export.S3Undef
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Arch.Export.UserEntryVlow

public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Cycle.Proof.User
namespace IsaWitness.Release.Export.UserSysUndefined
set_option autoImplicit false


/-- At the raise site the real handler preserves the projection regardless of
which opcode or dispatch path produced the error. -/
theorem sysUndefinedProjection {sX u : State} (ready : ExecW sX u)
    (enc : __InstrEnc) (word : BitVec 32) (e : exception)
    (kind : (IsUNDEFINED e || IsUNPREDICTABLE e) = true) :
    ∃ t, execHandler enc word e u = .error (.User (.Error_ExceptionTaken ())) t ∧
      ExceptionOutcomeFrom [] .undefined u t ∧ projRegs t = projRegs u := by
  letI : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
  exact undefined_projection ready enc word e kind

/-- The same handler result supplies the UNDEFINED branch of the synchronous
entry of the reached instruction, including a possible SEE retry. -/
theorem syncEntry_of_undefined (real : Type) [SailReal real] {inv : InventoryWitnesses}
    {s sF sX sExec u : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields} {e : exception}
    (reach : ReachExec s sF sX drawn w) (exec : ExecForm real inv w sX sExec d cs)
    (run : (cs.prog real d.fields).run sExec = .error (.User e) u)
    (kind : (IsUNDEFINED e || IsUNPREDICTABLE e) = true) (ready : ExecW sX u) :
    ∃ t, execHandler drawn.1 drawn.2 e u = .error (.User (.Error_ExceptionTaken ())) t ∧
      projRegs t = projRegs u ∧ SyncEntry real inv s t .undefined := by
  obtain ⟨t,taken,out,proj⟩ := sysUndefinedProjection ready drawn.1 drawn.2 e kind
  exact ⟨t,taken,proj,.undefined sF sX sExec u drawn w d cs e reach exec run kind taken out⟩

end IsaWitness.Release.Export.UserSysUndefined
