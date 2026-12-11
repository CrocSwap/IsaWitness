/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Parts
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
public import IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
public import IsaWitness.Std.Cycle.Proof.S7Classify
import all IsaWitness.Std.Cycle.Proof.S3Parts
public import IsaWitness.Std.Cycle.Kit.RunOutcome.Defs.FormRun
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Defs.FormRun

/-!
# S3 (c): one per-form run outcome, shared by `PartFormEnd` and `PartRetire`

`FormRunOutcome` is the fact proved once per witnessed form: from an execute-ready state, the case program never
returns a model error, raises only SEE / UNDEFINED / UNPREDICTABLE / `ExceptionTaken` as `User` errors, and keeps
`CycleExecReady` on a normal end (and on caught exceptions), `CycleEpilogueReady` after `ExceptionTaken`.
`partFormEnd_of_formRun` turns it into S3 part (c). `formRun_ok_cycleExecReady` is the end-state readiness
`PartRetire` needs.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **(c) from the per-form outcome.** -/
theorem partFormEnd_of_formRun
    (X : State → Prop) (hX0 : ∀ s, X s)
    (h : ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (d : DecodedForm inv),
      FormRunOutcome real inv X d) :
    PartFormEnd := by
  unfold PartFormEnd
  intro real _ _ inv w d henc hl c hc sX hU hX hM hctx
  obtain ⟨hk, hr⟩ := h real inv d w henc hl c hc sX hU hX hM (hX0 sX) hctx
  rcases hrun : (c.prog real d.fields).run sX with ⟨_, sR⟩ | ⟨e, tE⟩
  · rw [hrun] at hr
    exact Or.inl ⟨sR, rfl, ((cycleExecReady_iff sR).1 (cycleOutcomeReady_ok_iff.1 hr).1).1.user.el0⟩
  · rw [hrun] at hk
    cases e with
    | User e => exact Or.inr ⟨e, tE, rfl, hk⟩
    | _ => exact hk.elim

/-- **End-state readiness on a normal end** (for `PartRetire`). -/
theorem formRun_ok_cycleExecReady {real : Type} [SailReal real] {inv : InventoryWitnesses} {X : State → Prop}
    {d : DecodedForm inv} (h : FormRunOutcome real inv X d) (w : BitVec 32) (henc : d.witness.spec.encode d.fields = w)
    (hl : LdxpOverlap128Word w = false)
    (c : Case d.witness.spec.Fields)
    (hc : c ∈ d.witness.spec.cases) (sX sR : State) (hU : UserReady d.form sX) (hX : CycleExecReady sX)
    (hM : Mem.Store.MemPremises sX) (hx : X sX)
    (hctx : c.ctx.Holds sX.regs) (hrun : (c.prog real d.fields).run sX = .ok () sR) : CycleExecReady sR ∧ X sR := by
  have hr := (h w henc hl c hc sX hU hX hM hx hctx).2
  rw [hrun] at hr
  exact cycleOutcomeReady_ok_iff.1 hr

/-- **Per-family split.** The inventory-wide outcome follows from one fact per witnessed form, keyed by `Form`
(the witness for a form is unique in `inv`, so the fact may be stated about the form's own witness). -/
theorem formRun_of_forms {real : Type} [SailReal real] {inv : InventoryWitnesses} {X : State → Prop}
    (h : ∀ (f : Form) (W : FormWitness f) (hW : inv f = some W) (x : W.spec.Fields),
      FormRunOutcome real inv X ⟨f, W, hW, x⟩) (d : DecodedForm inv) : FormRunOutcome real inv X d := by
  rcases d with ⟨f, W, hW, x⟩
  exact h f W hW x

/-- **Witness independence.** The model-side outcome of `d.form` gives the run outcome of `d`'s own witness, in
any inventory (via `d.witness.step`). -/
theorem formRun_of_model {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {X : State → Prop} (d : DecodedForm inv)
    (hNotRes : ∀ r ∈ d.form.reserved, d.witness.spec.encode d.fields &&& r.1 ≠ r.2)
    (hM : ModelRunOutcome real X d.form) : FormRunOutcome real inv X d := by
  intro w henc hl c hc sX hU hX hMem hx hctx
  subst henc
  have hstep : (__DecodeA64 (real := real) 0 (d.witness.spec.encode d.fields) : SailM Unit) sX =
      (c.prog real d.fields).run sX := by
    have hs := d.witness.step
    unfold FormSpec.Step at hs
    split at hs
    · exact hs c hc real d.fields 0 sX hU hctx
    · exact hs c hc real d.fields 0 sX hU hctx
  rw [← hstep]
  exact hM (d.witness.spec.encode d.fields) ⟨d.witness.spec.encode_mask d.fields, hNotRes⟩ hl 0 sX hU hX hMem hx

/-- **The model-side outcome from one witness** (in practice the canonical one): its cases cover every
user-ready state, its encoder reaches every word of the form, and its step theorem ties each case to the model. -/
theorem model_of_witness {real : Type} [SailReal real] [SailReal.Laws real] {X : State → Prop} {f : Form}
    (W : FormWitness f)
    (h : ∀ (x : W.spec.Fields) (c : Case W.spec.Fields), c ∈ W.spec.cases →
      LdxpOverlap128Word (W.spec.encode x) = false → ∀ sX : State, UserReady f sX →
      CycleExecReady sX → Mem.Store.MemPremises sX → X sX → c.ctx.Holds sX.regs → FormRunResult X ((c.prog real x).run sX)) :
    ModelRunOutcome real X f := by
  intro w hm hl pc sX hU hX hMem hx
  obtain ⟨x, rfl⟩ := W.spec.encode_onto w hm.1 hm.2
  obtain ⟨c, hc, hctx⟩ := W.spec.covers sX hU
  have hstep : (__DecodeA64 (real := real) pc (W.spec.encode x) : SailM Unit) sX = (c.prog real x).run sX := by
    have hs := W.step
    unfold FormSpec.Step at hs
    split at hs
    · exact hs c hc real x pc sX hU hctx
    · exact hs c hc real x pc sX hU hctx
  rw [hstep]
  exact h x c hc hl sX hU hX hMem hx hctx


end

end IsaWitness.Std.Cycle.Proof
