/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3FormRunScopedCfg
public import IsaWitness.Std.Cycle.Proof.S3PartMidRetire
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Outcome

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.CycleExecuteFrames

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- End of the executing case, including an execution reached by SEE retry. -/
@[expose] def PartFormEndScopedCfg (S : ∀ {α : Type}, State → Call α → Prop) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor), S3Hyp inv s c acc → CfgScope s →
    ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
      (cs.prog real d.fields).CallArgs S (fun _ => True) →
      (∃ sR, (cs.prog real d.fields).run sExec = .ok () sR ∧ sR.regs.PSTATE.EL = 0#2) ∨
      (∃ e t, (cs.prog real d.fields).run sExec = .error (.User e) t ∧ AllowedExc e)

/-- Normal retirement and early EL0 retirement under the same scope as the run. -/
@[expose] def PartRetireScopedCfg (S : ∀ {α : Type}, State → Call α → Prop) : Prop :=
  (∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor), S3Hyp inv s c acc → CfgScope s →
    ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
    (cs.prog real d.fields).CallArgs S (fun _ => True) →
    ∀ sR, (cs.prog real d.fields).run sExec = .ok () sR →
      ∃ sP t, (PMUEvent PMU_EVENT_INST_RETIRED : SailM Unit) sR = .ok () sP ∧ userEnd sP = .ok () t ∧
        EndOfInstructionPost sR t ∧ t.regs.PSTATE.EL = 0#2 ∧ EdscrOk t) ∧
  (∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg)
    (acc : AccessDescriptor), S3Hyp inv s c acc → CfgScope s →
    ∀ sF sX sExec drawn w (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
    (cs.prog real d.fields).CallArgs S (fun _ => True) →
    ∀ sMid, (cs.prog real d.fields).run sExec = .error (.User (.Error_ExceptionTaken ())) sMid →
      sMid.regs.PSTATE.EL = 0#2 →
      ∃ t, userEnd sMid = .ok () t ∧ EndOfInstructionPost sMid t ∧ t.regs.PSTATE.EL = 0#2 ∧ EdscrOk t)

variable {S : ∀ {α : Type}, State → Call α → Prop}

theorem partFormEnd_of_runCfg (h : FormRunScopedByCfg S) : PartFormEndScopedCfg S := by
  intro real _ _ inv s c acc H cfg sF sX sExec drawn w d cs hr hf hs
  have ho := h real inv s c acc H cfg sF sX sExec drawn w d cs hr hf hs
  revert ho
  rcases (cs.prog real d.fields).run sExec with ⟨_, t⟩ | ⟨e,t⟩
  · exact fun h => Or.inl ⟨t, rfl, ((cycleExecReady_iff t).1 h.1).1.user.el0⟩
  · cases e with
    | User e => exact fun h => Or.inr ⟨e, t, rfl, h.1⟩
    | _ => exact fun h => h.elim

theorem partRetire_of_runCfg (h : FormRunScopedByCfg S) : PartRetireScopedCfg S := by
  constructor
  · intro real _ _ inv s c acc H cfg sF sX sExec drawn w d cs hr hf hs t ht
    have ho := h real inv s c acc H cfg sF sX sExec drawn w d cs hr hf hs
    rw [ht] at ho
    have hw : ExecW sX t := ho
    obtain ⟨step, ns⟩ := (cycleExecReady_iff t).1 hw.1
    exact retire_of_ready t step ns step.user.el0 (thisInstrA64_iff.1 hw.2.1.2) hw.2.2.2.1
  · intro real _ _ inv s c acc H cfg sF sX sExec drawn w d cs hr hf hs t ht hel
    have ho := h real inv s c acc H cfg sF sX sExec drawn w d cs hr hf hs
    rw [ht] at ho
    have hw : ExecW sX t := ho.2 hel
    exact (earlyEndDone_iff t).1 (earlyEndDone_of_execW hw).2

end
end IsaWitness.Std.Cycle.Proof
