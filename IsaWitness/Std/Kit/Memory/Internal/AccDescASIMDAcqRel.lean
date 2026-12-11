/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Memory.Internal.AccDescASIMD
import IsaWitness.Std.Model.ModelGenRun

@[expose] public section

/-! The frozen acquire/release SIMD and FP descriptor. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Mem

/-- The acquire/release flags that the frozen ordered descriptor sets after NewAccDesc. -/
def markASIMDAcqRel (op : MemOp) (acc : AccessDescriptor) : AccessDescriptor :=
  { acc with acqpc := op == .MemOp_LOAD, relsc := op == .MemOp_STORE }

theorem createAccDescASIMDAcqRel_eq (op : MemOp) (tagchecked : Bool) :
    CreateAccDescASIMDAcqRel op tagchecked =
      asimdDescriptorModel op false tagchecked (markASIMDAcqRel op) := by
  simp only [CreateAccDescASIMDAcqRel, asimdDescriptorModel, NewAccDesc, Undef.run, ModelGen.run_AccessDescriptor,
    noStreamingTagSuppression, ite_self, accASIMD, accGPR, markASIMDAcqRel,
    map_eq_pure_bind, bind_assoc, pure_bind, Bool.false_eq_true, ↓reduceIte]
  rfl


end IsaWitness.Std.Mem
