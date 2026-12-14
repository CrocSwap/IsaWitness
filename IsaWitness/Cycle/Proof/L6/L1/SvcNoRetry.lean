/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.SvcDecoded
public import IsaWitness.Cycle.Proof.L6.PremisesApi

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Release IsaWitness.Cycle.Proof.L6
namespace IsaWitness.Cycle.Proof.L6.L1
set_option autoImplicit false

/-- **M2 `svc_no_retry`**: an SVC instruction word cannot exit via `NoTargetRetryV2` once the
canonical SVC form witness is known never to raise `SEE`. -/
theorem svc_no_retry_of_noSee [IsaWitness.ModelIface.Step.L6Svc.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {canon inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (start : L1CycleStartPremises357S canon inv s c acc)
    (hw : Boundary.cycleSvcWord s ≠ none)
    (hNoSee : ∀ (W : FormWitness Form.svc_aarch64_instrs_system_exceptions_runtime_svc) (cs : Case W.spec.Fields) (x : W.spec.Fields)
        (sX s1 : State) (e : exception),
      canon Form.svc_aarch64_instrs_system_exceptions_runtime_svc = some W → cs ∈ W.spec.cases → cs.ctx.Holds sX.regs →
      (cs.prog real x).run sX = .error (.User e) s1 → IsSEE e = false) :
    ¬ NoTargetRetryV2 real inv s t := by
  rintro ⟨sF, sX, drawn, w, d, cs, e, s1, _, _, reach, cl, hc, hctx, hrun, see, _⟩
  have svc := svcWord_of_reachExec start.runState.aarch64 start.runState.hnoReset hw reach
  have hf : d.form = Form.svc_aarch64_instrs_system_exceptions_runtime_svc :=
    Option.some.inj ((classify_form cl).symm.trans (classifyForm_svc svc))
  clear cl
  obtain ⟨f, W, hi, x⟩ := d
  dsimp only at hf cs hc hctx hrun
  subst hf
  have hcanon : canon Form.svc_aarch64_instrs_system_exceptions_runtime_svc = some W := start.word.invCanon Form.svc_aarch64_instrs_system_exceptions_runtime_svc W hi
  have hfalse := hNoSee W cs x sX s1 e hcanon hc hctx hrun
  rw [hfalse] at see
  cases see

/-- From a 3-way cycle entry partition (non-SVC ∨ `NoTargetRetryV2` ∨ form entry), an SVC word
whose canonical witness raises no `SEE` must take the form-entry branch. -/
theorem svc_entry_of_partition [IsaWitness.ModelIface.Step.L6Svc.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real]
    {canon inv : InventoryWitnesses} {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {P : Prop}
    (start : L1CycleStartPremises357S canon inv s c acc)
    (hw : Boundary.cycleSvcWord s ≠ none)
    (hNoSee : ∀ (W : FormWitness Form.svc_aarch64_instrs_system_exceptions_runtime_svc) (cs : Case W.spec.Fields) (x : W.spec.Fields)
        (sX s1 : State) (e : exception),
      canon Form.svc_aarch64_instrs_system_exceptions_runtime_svc = some W → cs ∈ W.spec.cases → cs.ctx.Holds sX.regs →
      (cs.prog real x).run sX = .error (.User e) s1 → IsSEE e = false)
    (hpart : Boundary.cycleSvcWord s = none ∨ NoTargetRetryV2 real inv s t ∨ P) : P := by
  rcases hpart with hNone | hRetry | hForm
  · exact (hw hNone).elim
  · exact (svc_no_retry_of_noSee start hw hNoSee hRetry).elim
  · exact hForm

end IsaWitness.Cycle.Proof.L6.L1
