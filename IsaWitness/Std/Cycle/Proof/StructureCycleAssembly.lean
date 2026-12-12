/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.SystemDispatchAssembly
public import IsaWitness.Std.Cycle.Proof.S3EsbLink
import all IsaWitness.Std.Cycle.Proof.StructureEntryCycle
import all IsaWitness.Std.Cycle.Proof.SystemTable
import all IsaWitness.Std.Cycle.OutcomeDefs
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Release
open IsaWitness.Std.Exception.SvcDecode
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

/-- Every unresolved primitive dispatch requires the top bit of the actual
instruction, even for a case chosen after a SEE retry. -/
theorem systemSys_topBit {real : Type} [SailReal real] {inv : InventoryWitnesses}
    {w : BitVec 32} {x r : State} {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (form : ExecForm real inv w x r d cs) (op : d.form ∈ systemSys) :
    w.getLsbD 31 = true := by
  have all : systemSys.all (fun f => f.value.getLsbD 31) = true := by decide +kernel
  have bit := List.all_eq_true.mp all _ op
  change d.form.value.getLsbD 31 = true at bit
  rw [← execForm_mask form, BitVec.getLsbD_and] at bit
  exact (Bool.and_eq_true_iff.mp bit).1

/-- The residual case identifies a reached system form and the failed
dispatch obligation at its own footprint and decode state. -/
theorem entryStructure_dispatch (real : Type) [SailReal real] [SailReal.Laws real]
    (start : L1CycleStartPremises357S fullInventory s c acc) (cfg : CfgScope s)
    (hc : (__TopLevel (real := real) () : SailM Unit) s = .ok () t) (nz : t.regs.PSTATE.EL ≠ 0#2) :
    ((EntryOffsetFP s t ∨ StructureEntry real fullInventory s t) ∨
      (Boundary.cycleSvcWord s = none ∧
       ∃ f x dr w r, ∃ (d : DecodedForm fullInventory) (cs : Case d.witness.spec.Fields),
         ReachExec s f x dr w ∧ ExecForm real fullInventory w x r d cs ∧
         cycleA64Word s = some w ∧ w.getLsbD 31 = true ∧ d.form ∈ systemSys ∧
         ¬ SystemDispatchErrors (censusWritesFp d.witness) x)) ∧ EntryHostPC s t := by
  refine ⟨?_, entryHostPC_full real start cfg hc nz⟩
  apply Classical.byContradiction
  intro neg
  have no := fun h => neg (Or.inr h)
  apply neg
  apply Or.inl
  have H := start.toS3Hyp
  refine (entryStructure_full real start cfg hc nz ?_).1
  intro noSvc f x dr w r d cs reach form args mem
  apply systemOtherExit_of_parts H cfg noSvc reach form args mem
    (systemBTypeWrite_exit H reach form args) (systemUserSysExit H reach form args)
  intro op
  apply Classical.byContradiction
  intro bad
  exact no ⟨noSvc, f, x, dr, w, r, d, cs, reach, form, cycleA64Word_of_reachExec H reach,
    systemSys_topBit form op, op, bad⟩

end
end IsaWitness.Std.Cycle.Proof
