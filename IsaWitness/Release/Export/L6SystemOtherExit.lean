/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6SysAll
public import IsaWitness.Release.Export.L6Breakpoint
public import IsaWitness.Release.Export.L6HintCase
public import IsaWitness.Release.Export.L6SupervisorCase

public section
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.L6Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.L6
open IsaWitness.Release.Export.L6SysErrorCalls IsaWitness.Release.Export.L6SystemCases
open IsaWitness.Release.L6.L5A

namespace IsaWitness.Release.Export.L6Faults
set_option autoImplicit false

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s f x r : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

/-- Cover all residual system forms. Register dispatch uses the existing chip and OS
configuration scope of the cycle start. -/
theorem systemOtherExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (cfg : CfgScope s) (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (mem : d.form ∈ residualOther) : CaseExit s w d.form (cs.prog real d.fields) x r := by
  rcases residualOther_split _ mem with cand | user | sys | svc | wait
  · exact exactToCase (candidateExit start reach form cand)
  · exact hintCase start reach form user
  · exact exactToCase (systemSysActual start cfg reach form sys)
  · exact supervisorCase start reach form svc
  · exact timedCase start reach form wait

end IsaWitness.Release.Export.L6Faults
