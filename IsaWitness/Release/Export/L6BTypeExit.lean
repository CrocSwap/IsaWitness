/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6Breakpoint

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.L6Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.L6
open IsaWitness.Forms.Impl.Forms
namespace IsaWitness.Release.Export.L6Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000


open IsaWitness.Cycle.Proof.L6.L5A
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
open IsaWitness.Release.Export.L6SystemCases IsaWitness.Release.L6.L5A
open IsaWitness.Release.Export.L6Profile

variable {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
open IsaWitness.Cycle.Proof.L6.L2 IsaWitness.Cycle.Proof.L6.L5B
open IsaWitness.Forms.Impl.Forms.System IsaWitness.Release.Export.L6FaultOrderProfile

def systemBTypeWrite := [Brk.form, Hlt.form, PaciaHint.form, PacibHint.form]

theorem bTypeTable : ∀ op ∈ systemCensusCandidates,
    ((fullInventory op).map fun wit => wit.effects.writes.contains (.field .BTypeCompatible)) =
      some (systemBTypeWrite.contains op) := by
  decide +kernel

theorem bTypeExit (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ systemBTypeWrite) :
    Loc.field .BTypeCompatible ∈ d.witness.effects.writes ∧
      L5C.ExactFormExit (cs.prog real d.fields) x r := by
  have sub : ∀ op ∈ systemBTypeWrite, op ∈ systemCensusCandidates := by decide +kernel
  have hit := sub _ h
  have table := bTypeTable _ hit
  rw [(l1CycleStart357S_toS3HypFullG start).invCanon _ _ d.inInv] at table
  simp only [Option.map_some, Option.some.injEq] at table
  exact ⟨List.contains_iff_mem.mp (table.trans (List.contains_iff_mem.mpr h)),
    candidateExit start reach form hit⟩

end IsaWitness.Release.Export.L6Faults
