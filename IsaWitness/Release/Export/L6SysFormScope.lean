/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6UserSysProjection
public import IsaWitness.Release.Export.L6ClassCycle
import IsaWitness.Release.Export.L6SysEsbActual
import IsaWitness.Release.S3V2Wiring
import IsaWitness.Release.Export.SveV1.Step

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Cycle.Proof.L6
open IsaWitness.Cycle.Proof.L6.L2 IsaWitness.Cycle.Proof.L6.L5B
open IsaWitness.Release.Export.L6Retry IsaWitness.Release.Export.L6Faults

namespace IsaWitness.Release.Export.L6SysErrorCalls
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

variable {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s f x r : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

/-- Derive both the census arguments and the ESB restriction from the executed
form and the structural word premises, including a retry after SEE. -/
theorem sysFormArgs (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x drawn w) (form : ExecForm real inv w x r d cs) :
    (cs.prog real d.fields).CallArgs
      (fun u a => ErrorCallQ u a ∧ EsbRunR (censusWritesFp d.witness) x u a)
      (fun _ => True) := by
  have H := l1CycleStart357S_toS3HypFullG start
  have args := scope357 (real := real) start f x r drawn w d cs reach form
  have cen := IsaWitness.Cycle.Proof.S3V2Top.Facts.census_enc_v2 inv s c acc H _ _ d.inInv
  have q : (cs.prog real d.fields).CallArgs @ErrorCallQ (fun _ => True) :=
    Prog.CallArgs.and args (cen.2.2.2.1 real cs form.1 d.fields)
  have esb := L6SysEsb.actual_callArgs IsaWitness.Export.S4.s4_fetchInstr H reach form
  exact Prog.CallArgs.and q esb

/-- All user system errors at the reached state with the actual census footprint. -/
theorem userSysAtForm (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x drawn w) (form : ExecForm real inv w x r d cs) :
    let W := censusWritesFp d.witness
    (cs.prog real d.fields).CallArgs
      (fun u a => ErrorCallQ u a ∧ EsbRunR W x u a) (fun _ => True) ∧
    ErrorCalls (fun u a => ErrorCallQ u a ∧ EsbRunR W x u a)
      W [.userSys] x @PartTakenTerm :=
  ⟨sysFormArgs start reach form,
    userSysScoped (formGapCtx (l1CycleStart357S_toS3HypFullG start) reach form).1⟩

end IsaWitness.Release.Export.L6SysErrorCalls
