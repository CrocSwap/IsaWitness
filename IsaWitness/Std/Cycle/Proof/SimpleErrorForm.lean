/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.OrderAddImm
public import IsaWitness.Std.Cycle.Proof.AlignErrorCalls
public import IsaWitness.Std.Cycle.Proof.AccessErrorCalls
public import IsaWitness.Std.Cycle.Proof.QuietFormReturn
import all IsaWitness.Std.Cycle.Proof.S3DrawsInventoryFree
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Base.Inventory.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Release
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}

@[expose] def simpleKinds : List CallKind :=
  [.branchTargetException, .barrier, .barrierExt, .query, .spAlignmentFault, .alignmentAbort,
   .fpAccessTrap, .systemAccessTrap]

theorem simpleErrorCalls (W : Footprint) (r : State) : ErrorCalls W simpleKinds r @PartTakenTerm :=
  ErrorCalls.append (ErrorCalls.append (btiErrorCalls W r @PartTakenTerm) (alignErrorCalls W r @PartTakenTerm))
    (accessErrorCalls W r @PartTakenTerm)

@[expose] def SimpleErrorForm {f : Form} (w : FormWitness f) : Prop :=
  (∀ k ∈ w.effects.calls, k ∈ simpleKinds) ∧
  ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, ErrorOrder (cs.prog real x)

theorem simpleErrorForm_add : SimpleErrorForm Forms.AddSubImm.Add.witness :=
  ⟨by decide +kernel, order_addImm⟩

/-- The exact local alternatives used by the register error proof. -/
@[expose] def ErrorCase (real : Type) [SailReal real] (r : State) (d : DecodedForm inv)
    (cs : Case d.witness.spec.Fields) : Prop :=
  (cs.prog real d.fields).Returns ∨
  ∃ term : ∀ {α : Type}, Call α → Prop,
    (cs.prog real d.fields).ErrorQuiet (Exception.Iesb.entryReadLocs ++ userLocs) @term ∧
    ErrorCalls (censusWritesFp d.witness) d.witness.effects.calls r @term

-- CORE: specialize the static order proof with the actual decoded fields and draw safety.
theorem SimpleErrorForm.at_case {r : State} {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (h : SimpleErrorForm d.witness) (H : S3HypBase inv s c acc)
    (hc : cs ∈ d.witness.spec.cases) : ErrorCase real r d cs := by
  have safe := S3PartTakenCensusV2.drawsSafe_fullInventory_free _ _ (H.invCanon _ _ d.inInv) real cs hc d.fields
  exact Or.inr ⟨@PartTakenTerm, (h.2 cs hc real d.fields).quiet safe,
    ErrorCalls.subset (simpleErrorCalls _ _) h.1⟩

-- CORE: separate the forms with no errors and the static family from the remaining reachable cases.
theorem otherFormRegs_of_remaining (H : S3HypBase inv s c acc)
    (remaining : ∀ sF sX drawn w r (d : DecodedForm inv) (cs : Case d.witness.spec.Fields),
      ReachExec s sF sX drawn w → ExecForm real inv w sX r d cs →
      ¬ SimpleErrorForm d.witness → ¬ (d.witness.effects.calls = [] ∧ d.witness.effects.raises = false) →
      ErrorCase real r d cs) : OtherFormRegs real inv s := by
  apply otherFormRegs_of_census H
  intro f x dr w r d cs reach form
  by_cases h : SimpleErrorForm d.witness
  · exact h.at_case (d := d) H form.1
  by_cases hq : d.witness.effects.calls = [] ∧ d.witness.effects.raises = false
  · exact .inl (quietForm_return H (d := d) hq.1 hq.2 form.1)
  exact remaining f x dr w r d cs reach form h hq

end
end IsaWitness.Std.Cycle.Proof

