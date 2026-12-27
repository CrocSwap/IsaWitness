/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.FaultCutCompose
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.S3WBMap
public import IsaWitness.Cycle.Export.UserTranslationFacts
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.AtomicFailFrame
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.CutUniqueV3
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.NoSveTraceEq
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Internal.Trace.DataTrace.OrderedCutV3
public import IsaWitness.Release.Export.UserReadMap

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Leak IsaWitness.Cycle.Proof.User.Translation
namespace IsaWitness.Release.Export.Memory.Atomic
set_option autoImplicit false

theorem mem_storeRanges {start : Nat} {ns : List Nat} {b : Bool × BitVec 64}
    (h : b ∈ flatAccessBytes (storeRanges start ns)) : ∃ i < ns.sum, b = (true, BitVec.ofNat 64
      (start + i)) := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  have hl := storeRanges_length start ns
  have ei := (List.getElem?_eq_getElem hi).symm.trans (storeRanges_index start ns i (by omega))
  rw [e] at ei
  exact ⟨i, by omega, Option.some.inj ei⟩

end IsaWitness.Release.Export.Memory.Atomic
