/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.SpAlign
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcClassify
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.AllForms

@[expose] public section
open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
open IsaWitness.Cycle.Proof.User IsaWitness.Cycle.Proof.AllForms
open IsaWitness.Forms.Impl
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace IsaWitness.Release.Export.SvcOnly

def otherKinds : List CallKind :=
  [.alignmentAbort, .atomic, .barrier, .branchTargetException, .debug,
   .exclusivePass, .failDsbTransaction, .fpAccessTrap, .gcsPop, .gcsPush,
   .load64B, .pac, .profile, .read, .readP,
   .setExclusive, .softwareBreakpoint, .spAlignmentFault, .store64B, .store64BRet,
   .sys, .sysInstr128, .systemAccessTrap, .takeException, .timedWait,
   .userSys, .write, .writeP,
   .defect .ldxpOverlap128]

private noncomputable def kindsCheck (f : Form) : Bool :=
  match fullInventory f with
  | none => true
  | some wit => decide (f = Forms.System.Svc.form) || wit.effects.calls.all otherKinds.contains

private theorem kindsChecked : allForms.all kindsCheck = true := by decide +kernel

theorem otherKinds_of_form {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {w : BitVec 32} {sX sExec : State} {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (canon : fullInventory d.form = some d.witness)
    (form : ExecForm real inv w sX sExec d cs) (ns : SvcDecode.IsSvcWord w = false) :
    ∀ k ∈ d.witness.effects.calls, k ∈ otherKinds := by
  have both : d.form ∈ allForms ∧ matchesForm d.form w = true := by
    rcases form.2.2 with ⟨hcl, _⟩ | ⟨_, _, _, _, _, _, _, _, hca, _⟩
    · have hcf := classify_form hcl
      unfold classifyForm at hcf
      have hp := List.find?_some hcf
      exact ⟨List.mem_of_find?_eq_some hcf, hp⟩
    · have hcf := classifyAbove_form hca
      unfold classifyFormAbove at hcf
      have hp := List.find?_some hcf
      simp only [Bool.and_eq_true] at hp
      exact ⟨List.mem_of_find?_eq_some hcf, hp.2⟩
  have ne : d.form ≠ Forms.System.Svc.form := by
    intro h
    have hm := both.2
    rw [h] at hm
    have bad : SvcDecode.IsSvcWord w = true := (Bool.and_eq_true_iff.mp hm).1
    exact Bool.false_ne_true (ns.symm.trans bad)
  have hc := List.all_eq_true.mp kindsChecked d.form both.1
  simpa [kindsCheck, canon, ne] using hc

end IsaWitness.Release.Export.SvcOnly
