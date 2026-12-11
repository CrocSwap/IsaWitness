/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.System.ImmediateComplete
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
public import IsaWitness.Std.UserView.Leak.Internal.Leak.FormClassTable
import all IsaWitness.Std.Forms.System.ImmediateComplete
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleBranchPair
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMsrImmediateLeaves
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeSeg67
import all IsaWitness.Std.UserView.UserView.ReleaseProjection.Part09

/-! Paired cycle certificate for the exact MSR immediate release form. -/

section
namespace IsaWitness.Std.Leak

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Leak
open IsaWitness.Std.Forms.System IsaWitness.Std.Forms.System.MsrImmediate
open IsaWitness.Std.SimdAccess

set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1200000

private theorem noEventPair_raise (fault : IsaWitness.Std.State → exception) :
    NoEventPair (Prog.raise fault).run := by
  intro D s t a b low left right
  unfold Prog.run at left
  cases left

private theorem noEventPair_bump (site : Nat) (prog : Prog) (body : NoEventPair prog.run) :
    NoEventPair (Prog.bump site prog).run := by
  intro D s t a b low left right
  exact body (s := bumpState site s) (t := bumpState site t) (lowEq_bump site low) (by simpa only [Prog.run_bump] using left)
    (by simpa only [Prog.run_bump] using right)

private theorem noEventPair_bumps (sites : List Nat) (prog : Prog) (body : NoEventPair prog.run) :
    NoEventPair (BtiStep.bumps sites prog).run := by
  induction sites with
  | nil => exact body
  | cons site sites ih => exact noEventPair_bump site _ ih

private theorem noEventPair_testRegs (test : Regs → Bool) (yes no : Prog)
    (publicTest : ∀ a b, UserContentRegsEq a b → test a = test b)
    (hit : NoEventPair yes.run) (miss : NoEventPair no.run) :
    NoEventPair (testRegs test yes no).run := by
  intro D s t a b low left right
  have agree := publicTest _ _ low.regs
  cases h : test s.regs
  · exact miss low
      (by simpa only [testRegs, Prog.run_test, h, Bool.false_eq_true, ite_false] using left)
      (by simpa only [testRegs, Prog.run_test, ← agree, h, Bool.false_eq_true, ite_false] using right)
  · exact hit low
      (by simpa only [testRegs, Prog.run_test, h, ite_true] using left)
      (by simpa only [testRegs, Prog.run_test, ← agree, h, ite_true] using right)

private theorem noEventPair_trapThen (el : BitVec 2) (tail : Prog) :
    NoEventPair (trapThen el tail).run := by
  intro D s t a b low left right
  simp only [trapThen, Prog.run_call, Call.run, Exc.run] at left
  cases actual : AArch64_SystemAccessTrap el 24 s with
  | ok u mid => exact (IsaWitness.Std.UserView.Decode.systemAccessTrap_noOk el 24 s u mid actual).elim
  | error why failed => simp only [actual] at left; cases left

private theorem writePstate_pair (field : PSTATEField) (crm : BitVec 4)
    (allowed : selectedField field = true) : NoEventPair (writePState field crm).run := by
  intro D s t a b low left right
  rw [writePState_run] at left right
  exact selectedImmediate_pair field crm allowed low left right

private theorem askEL2_pair (k : Bool → Prog) (tail : ∀ flag, NoEventPair (k flag).run) :
    NoEventPair (askEL2 k).run := by
  unfold askEL2
  refine noEventPair_testRegs hasEL2 _ _ (fun _ _ h => (congrArg hasEL2 h).symm) ?_ (tail false)
  refine noEventPair_testRegs hasEL3 _ _ (fun _ _ h => (congrArg hasEL3 h).symm) ?_ (tail true)
  refine noEventPair_bump 490 _ ?_
  refine noEventPair_testRegs nonSecure _ _ (fun _ _ h => (congrArg nonSecure h).symm) (tail true) ?_
  refine noEventPair_testRegs secureEL2 _ _ (fun _ _ h => (congrArg secureEL2 h).symm) ?_ (tail false)
  refine noEventPair_bumps [490, 487, 488] _ ?_
  exact noEventPair_testRegs secureEL2Allowed _ _ (fun _ _ h => (congrArg secureEL2Allowed h).symm)
    (tail true) (tail false)

private theorem askHost_pair (k : Bool → Prog) (tail : ∀ flag, NoEventPair (k flag).run) :
    NoEventPair (askHost k).run := by
  let ifEL2 := askEL2 fun enabled => if enabled then testRegs hostBits (k true) (k false) else k false
  have el2 : NoEventPair ifEL2.run := by
    change NoEventPair (askEL2 _).run
    apply askEL2_pair
    rintro (_ | _)
    · exact tail false
    · exact noEventPair_testRegs hostBits _ _ (fun _ _ h => (congrArg hostBits h).symm) (tail true) (tail false)
  have has3 : NoEventPair
      (testRegs hasEL3 (Prog.bump 490 (BtiStep.bumps [487, 488] ifEL2))
        (BtiStep.bumps [487, 488] ifEL2)).run :=
    noEventPair_testRegs hasEL3 _ _ (fun _ _ h => (congrArg hasEL3 h).symm)
      (noEventPair_bump 490 _ (noEventPair_bumps [487, 488] _ el2)) (noEventPair_bumps [487, 488] _ el2)
  intro D s t a b low left right
  exact noEventPair_testRegs (fun r => featureAt r .FEAT_VHE) _ _
    (fun _ _ h => (congrArg (fun r => featureAt r .FEAT_VHE) h).symm)
    has3 (tail false) low left right

private theorem daifTrap_pair (field : PSTATEField) (crm : BitVec 4) :
    NoEventPair (daifTrap field crm).run := by
  unfold daifTrap
  apply askEL2_pair
  rintro (_ | _)
  · exact noEventPair_trapThen _ _
  · exact noEventPair_testRegs hcrTge _ _ (fun _ _ h => (congrArg hcrTge h).symm)
      (noEventPair_trapThen _ _) (noEventPair_trapThen _ _)

private theorem daif_pair (field : PSTATEField) (crm : BitVec 4) (allowed : selectedField field = true) :
    NoEventPair (daif field crm).run := by
  unfold daif
  apply askHost_pair
  rintro (_ | _)
  · exact noEventPair_testRegs umaTrap _ _ (fun _ _ h => (congrArg umaTrap h).symm)
      (daifTrap_pair _ _) (writePstate_pair _ _ allowed)
  · exact daifTrap_pair _ _

private theorem featureGate_pair (feat : Feature) (field : PSTATEField) (crm : BitVec 4)
    (allowed : selectedField field = true) : NoEventPair (featureGate feat field crm).run :=
  noEventPair_testRegs _ _ _ (fun _ _ same => (congrArg (fun r => featureAt r feat) same).symm)
    (writePstate_pair field crm allowed) (noEventPair_raise _)

private theorem selected_pair (op : BitVec 3) (crm : BitVec 4) : NoEventPair (selected op crm).run := by
  rcases opCases op with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [selected]
  all_goals repeat' first
    | exact featureGate_pair _ _ _ rfl
    | exact daif_pair _ _ rfl
    | exact noEventPair_raise _
    | split

private theorem continuation_pair (op1 op2 : BitVec 3) (crm : BitVec 4) :
    NoEventPair (continuation op1 op2 crm).run := by
  unfold continuation
  apply noEventPair_bump
  split
  · exact noEventPair_bump _ _ (selected_pair _ _)
  · exact noEventPair_raise _

private theorem fullBody_paired (bti : Bool) (x : Fields) : ActionLeakPreserved (fullBody bti x).run := by
  unfold fullBody
  split
  · exact actionLeak_of_noEventPair (noEventPair_raise _)
  · apply eod_actionLeakPreserved
    change ActionLeakPreserved (do
      AArch64_CheckSystemAccess 0#2 x.op1 4#4 x.crm x.op2 31#5 0#1
      (continuation x.op1 x.op2 x.crm).run)
    exact accessCheck_actionLeakPreserved 0#2 x.op1 4#4 x.crm x.op2 31#5 0#1 _
      (actionLeak_of_noEventPair (continuation_pair _ _ _))

public theorem msrImmediate_formStepSound : FormStepSound (classifyForm fullWitness) fullWitness := by
  apply FormStepSound.of_action rfl
  intro c hc real _ x
  change c ∈ EodCases.cases fullBody form.seeIndex [] at hc
  unfold EodCases.cases at hc
  rcases List.mem_cons.mp hc with rfl | hx
  · exact prefix_actionLeakPreserved _ _ _ (fullBody_paired false x)
  · obtain rfl := List.mem_singleton.mp hx
    exact prefix_actionLeakPreserved _ _ _ (fullBody_paired true x)

end IsaWitness.Std.Leak
end

public section
namespace IsaWitness.Std.Leak
open ArmFull IsaWitness.Std IsaWitness.Std.Forms.System IsaWitness.Std.UserView

/-- Certificate for the exact entry of the MSR immediate form in the release projection. -/
theorem msrImmediate_releaseFormStepSound :
    ∃ entry ∈ releaseFormInputs, entry.1 = MsrImmediate.form ∧
      FormStepSound (classifyForm entry.2.val) entry.2.val := by
  let entry : Σ form : Form,
      { witness : FormWitness form // liftable systemProfile witness.spec witness.effects = true } :=
    ⟨MsrImmediate.form, ⟨MsrImmediate.fullWitness, by decide +kernel⟩⟩
  have inPart : entry ∈ projectionInputs09 :=
    List.mem_iff_getElem.mpr ⟨0, by decide +kernel, rfl⟩
  refine ⟨entry, ?_, rfl, msrImmediate_formStepSound⟩
  simp only [releaseFormInputs_eq, List.mem_append, inPart, true_or, or_true]

end IsaWitness.Std.Leak
end
