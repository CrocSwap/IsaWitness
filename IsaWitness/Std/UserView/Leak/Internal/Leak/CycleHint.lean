/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.System.Hint
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FormClassTable
import all IsaWitness.Std.Forms.System.Hint
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleHintWait
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMsrImmediateLeaves
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSystemPrefix
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part05

/-! Paired cases for the exact HINT release witness. -/

section
namespace IsaWitness.Std.Leak

open Sail ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Forms.System.Hint
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1200000

private theorem callKind {crm : BitVec 4} {op2 : BitVec 3} {op : SystemHintOp}
    (h : kind crm op2 = .call op) :
    op = .SystemHintOp_WFE ∨ op = .SystemHintOp_WFI ∨ op = .SystemHintOp_SEVL := by
  unfold kind at h
  split at h <;> cases h <;> simp

private theorem noEventPair_done : NoEventPair Prog.done.run := by
  intro _ _ _ _ _ low left right
  rw [Prog.run_done] at left right
  cases left
  cases right
  exact ⟨rfl, rfl, low⟩

private theorem noEventPair_raise (fault : IsaWitness.Std.State → exception) :
    NoEventPair (Prog.raise fault).run := by
  intro _ _ _ _ _ _ left _
  unfold Prog.run at left
  cases left

private theorem callP_paired (op : SystemHintOp)
    (paired : NoEventPair (execute_aarch64_instrs_system_hints op)) :
    ActionLeakPreserved (callP op).run := by
  apply actionLeak_of_noEventPair
  intro _ _ _ _ _ low left right
  rw [← callP_run] at left right
  exact paired low left right

private theorem feature_body (bti : Bool) (f : Feature) :
    ActionLeakPreserved
      (Prog.test (fun s => featureAt s.regs f)
        (EodCases.eodW bti .done) (EodCases.eodW bti skipped)).run := by
  apply ActionLeakPreserved.intro
  intro D s t a b low left right reads va maint pc
  have eq : featureAt s.regs f = featureAt t.regs f :=
    (congrArg (fun r => featureAt r f) low.regs).symm
  simp only [Prog.run_test, ← eq] at left right
  split at left
  · rename_i enabled
    rw [ite_eq_left enabled] at right
    exact ActionLeakPreserved.elim
      (eod_actionLeakPreserved bti .done (actionLeak_of_noEventPair noEventPair_done))
      low left right reads va maint pc
  · rename_i disabled
    rw [ite_eq_right disabled] at right
    exact ActionLeakPreserved.elim
      (eod_actionLeakPreserved bti skipped (actionLeak_of_noEventPair (noEventPair_raise _)))
      low left right reads va maint pc

private theorem hint_body_paired (bti : Bool) (x : Fields) :
    ActionLeakPreserved (body bti x).run := by
  unfold body
  split
  · exact eod_actionLeakPreserved _ _ (actionLeak_of_noEventPair noEventPair_done)
  · rename_i op selected
    apply eod_actionLeakPreserved
    rcases callKind selected with rfl | rfl | rfl
    · exact callP_paired _ exactWfe_pair
    · exact callP_paired _ exactWfi_pair
    · exact callP_paired _ exactSevl_pair
  · exact feature_body _ _
  · exact actionLeak_of_noEventPair (noEventPair_raise _)
  · exact eod_actionLeakPreserved _ _ (actionLeak_of_noEventPair (noEventPair_raise _))

public theorem hint_case_actionLeakPreserved
    (c : Case witness.spec.Fields) (hc : c ∈ witness.spec.cases)
    (real : Type) [SailReal real] (x : witness.spec.Fields) :
    ActionLeakPreserved (c.prog real x).run := by
  change c ∈ EodCases.cases body form.seeIndex [4018] at hc
  unfold EodCases.cases at hc
  rcases List.mem_cons.mp hc with rfl | ht
  · exact prefix_actionLeakPreserved _ _ _ (hint_body_paired false x)
  · obtain rfl := List.mem_singleton.mp ht
    exact prefix_actionLeakPreserved _ _ _ (hint_body_paired true x)

public theorem hint_formStepSound : FormStepSound (classifyForm witness) witness := by
  apply FormStepSound.of_action rfl
  intro c hc real _ x
  exact hint_case_actionLeakPreserved c hc real x

open IsaWitness.Std.UserView in
/-- The exact HINT entry in the release projection. -/
public theorem hint_releaseFormStepSound :
    ∃ entry ∈ releaseFormInputs, entry.1 = form ∧
      FormStepSound (classifyForm entry.2.val) entry.2.val := by
  let entry : Σ f : Form,
      { w : FormWitness f // liftable systemProfile w.spec w.effects = true } :=
    ⟨form, ⟨witness, by decide +kernel⟩⟩
  have inPart : entry ∈ projectionInputs05 :=
    List.mem_iff_getElem.mpr ⟨2, by decide +kernel, rfl⟩
  refine ⟨entry, ?_, rfl, hint_formStepSound⟩
  simp only [releaseFormInputs_eq, List.mem_append, inPart, true_or, or_true]

end IsaWitness.Std.Leak
end
