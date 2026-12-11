/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Kit.RunOutcome.Defs.FormRun

/-! Definitions of the version-2 per-form run outcome (decision 224, rule 7: `FormRunOutcome` and `PartFormEnd`
stay). Version 2 adds the bundle L1 already uses at `sX`: the cycle hypotheses `S3Hyp inv s c acc` and the reach
`ReachExec s sF sX drawn w` of the execute-ready state from the cycle start. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

@[expose] public section

/-- The allowed outcome of one case-program run, version 2: the error kinds of `FormRunResult`, and on a normal
end execution readiness with the frame `X`. The epilogue obligation after `ExceptionTaken` and readiness after a
caught error are dropped: no consumer uses them (decision 224, option A). -/
def FormRunResultV2 (X : State → Prop) (r : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  match r with
  | .ok _ t => CycleExecReady t ∧ X t
  | .error (.User e) _ => (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true
  | .error _ _ => False

/-- **Per-form run outcome, version 2.** As `FormRunOutcome`, with `S3Hyp` at the cycle start `s` and
`ReachExec s sF sX drawn w` for the execute-ready state `sX` and its word `w`. -/
def FormRunOutcomeV2 (real : Type) [SailReal real] (inv : InventoryWitnesses) (X : State → Prop)
    (d : DecodedForm inv) : Prop :=
  ∀ (s : State) (cfg : Translate.Cfg) (acc : AccessDescriptor), S3Hyp inv s cfg acc →
  ∀ (sF sX : State) (drawn : __InstrEnc × BitVec 32) (w : BitVec 32), ReachExec s sF sX drawn w →
    d.witness.spec.encode d.fields = w → LdxpOverlap128Word w = false →
    ∀ (c : Case d.witness.spec.Fields), c ∈ d.witness.spec.cases →
    UserReady d.form sX → CycleExecReady sX → Mem.Store.MemPremises sX → X sX → c.ctx.Holds sX.regs →
      FormRunResultV2 X ((c.prog real d.fields).run sX)

/-- **S3 part (c), version 2.** `PartFormEnd` with the same bundle. -/
def PartFormEndV2 : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State)
    (cfg : Translate.Cfg) (acc : AccessDescriptor), S3Hyp inv s cfg acc →
  ∀ (sF sX : State) (drawn : __InstrEnc × BitVec 32) (w : BitVec 32), ReachExec s sF sX drawn w →
  ∀ (d : DecodedForm inv), d.witness.spec.encode d.fields = w → LdxpOverlap128Word w = false →
    ∀ (c : Case d.witness.spec.Fields), c ∈ d.witness.spec.cases →
    UserReady d.form sX → CycleExecReady sX → Mem.Store.MemPremises sX → c.ctx.Holds sX.regs →
      (∃ sR, (c.prog real d.fields).run sX = .ok () sR ∧ sR.regs.PSTATE.EL = 0#2) ∨
      (∃ e tE, (c.prog real d.fields).run sX = .error (.User e) tE ∧
        (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true)

end

end IsaWitness.Std.Cycle.Proof
