/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.MoveWide.Movz
public import IsaWitness.Std.Kit.BtiEffects

@[expose] public section

/-!
# MOVZ: the complete form bundle (schema v2.3.1b demonstration)

`witness : FormWitness form` packages the specification, the step theorem and the effects: MOVZ writes one
general-purpose register (and `SEE`), makes no call but the FEAT_BTI branch-target check, has no value-relevant
draw, and raises UNDEFINED on its reserved encodings.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.BtiStep
set_option autoImplicit false

namespace IsaWitness.Std.Forms.MoveWide.Movz

theorem prog_writes (op : MoveWideOp) (x : Fields) : (execProg op x).Writes allGprs := by
  unfold execProg
  split
  · exact .raise
  · refine .bump (.setRegs (fun l hl => ?_) .done)
    unfold footprint at hl
    split at hl
    · simp only [List.mem_singleton] at hl
      subst hl
      exact gpr_mem_allGprs _
    · simp at hl

theorem prog_calls (op : MoveWideOp) (x : Fields) : (execProg op x).Calls [] := by
  unfold execProg; split
  · exact .raise
  · exact .bump (.setRegs .done)

theorem prog_choices (op : MoveWideOp) (x : Fields) : (execProg op x).ChoiceSites [] := by
  unfold execProg; split
  · exact .raise
  · exact .bump (.setRegs .done)

noncomputable def effects : FormEffects spec :=
  BtiStep.effects (execSpec .MoveWideOp_Z) [4661] encode allGprs (prog_writes .MoveWideOp_Z) [] (prog_calls _) []
    (prog_choices _) true (fun h => absurd h (by decide))

noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects


end IsaWitness.Std.Forms.MoveWide.Movz
