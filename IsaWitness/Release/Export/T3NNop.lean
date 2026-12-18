/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CardW11

@[expose] public noncomputable section
set_option autoImplicit false
namespace IsaWitness.Release.Export.T3NLaunch
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Release IsaWitness.Std.Translate
open IsaWitness.Release.Export.CardCycle IsaWitness.Release.Export.CardCore
open IsaWitness.Release.Export.S3Rebuild IsaWitness.Release.Export.L6Retry
open IsaWitness.Release.Export.SvebM1b IsaWitness.Forms.Impl

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

def hintZero : Forms.System.Hint.Fields := ⟨0#4, 0#3, by decide +kernel⟩

private theorem shape (real : Type) [SailReal real] :
    ∀ c ∈ Forms.System.Hint.data.cases,
      BtiShape Forms.System.Hint.form.seeIndex [4018] .done (c.prog real hintZero) := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | h
  · exact ⟨false, rfl⟩
  rcases List.mem_cons.1 h with rfl | h
  · exact ⟨true, rfl⟩
  cases h

theorem nop_case {real : Type} [SailReal real] (d : DecodedForm fullInventory)
    (hd : classify fullInventory 0xd503201f#32 = some d)
    (cs : Case d.witness.spec.Fields) (hc : cs ∈ d.witness.spec.cases) :
    BtiShape Forms.System.Hint.form.seeIndex [4018] .done (cs.prog real d.fields) := by
  haveI := IsaWitness.Release.Export.L6Retry.formsOpen
  haveI := IsaWitness.Release.missingSysStep_inst
  exact case_transfer (IsaWitness.Forms.Export.instance (Q := @CensusEncQV2) (V := quiet))
    rfl (fun _ _ h => h) _ Forms.System.Hint.data rfl 0xd503201f#32 (by decide +kernel)
    hintZero rfl _ (shape real) d hd cs hc

theorem nop_arm {real : Type} [SailReal real] [SailReal.Laws real] {u : State}
    {c : Cfg} {acc : AccessDescriptor} (H : S3HypFullG fullInventory fullInventory u c acc)
    (hbt : u.regs.PSTATE.BTYPE = 0#2) :
    FormRunOkAt real fullInventory u 0xd503201f#32 := by
  haveI := IsaWitness.Export.S3Fetch.facts
  have hS4 := IsaWitness.Export.S4.s4_fetchInstr
  intro sF sX sExec drawn d cs reach hform
  have hb : ∀ q : State, q.regs = Register.SEE.set Forms.System.Hint.form.seeIndex sX.regs →
      btiFault q = false := by
    intro q eq
    have h := site_bti hS4 Forms.System.Hint.form.seeIndex H reach hbt
    unfold btiFault at h ⊢
    rw [eq]; exact h
  obtain ⟨hc, _, hroute⟩ := hform
  rcases hroute with ⟨hcl, rfl⟩ | ⟨d0, c0, e, hcl0, hc0, _, hrun0, _⟩
  · obtain ⟨t, hr, ht, _⟩ := btiShape_run _ _ _ _ (nop_case (real := real) d hcl cs hc) _ hb
    refine ⟨t, hr, ?_⟩
    rw [ht]
    show sExec.regs.PSTATE.EL = 0#2
    rw [(reach_regs hS4 H reach).2.2]
    exact H.ready.el0
  · obtain ⟨t, hr, _⟩ := btiShape_run _ _ _ _ (nop_case (real := real) d0 hcl0 c0 hc0) _ hb
    rw [hr] at hrun0
    change EStateM.Result.ok () t = _ at hrun0
    cases hrun0

end IsaWitness.Release.Export.T3NLaunch
