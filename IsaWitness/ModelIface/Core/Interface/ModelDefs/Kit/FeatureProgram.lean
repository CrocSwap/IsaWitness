/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureGate.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.FeatureProgram.Defs
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.FeatureProgram` that ModelFacts
statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.FeatureProgram
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
/-- (D661) The proof component of `wrap`: supplied by Core.P, and to Arch by `ForArch`. -/
class WrapProofs : Prop where
  prog_reads : ∀ {F : Type} (f : Feature) (spec : BtiStep.ExecSpec F) (x : F),
    Prog.Reads (.field .FeatureImpl :: spec.reads)
      (.test (fun s => featureAt s.regs f) (spec.prog x) (.raise (fun _ => .Error_Undefined ())))

def wrap [P : WrapProofs] {F : Type} (f : Feature) (spec : BtiStep.ExecSpec F) : BtiStep.ExecSpec F
    where
  prog x := .test (fun s => featureAt s.regs f) (spec.prog x) (.raise (fun _ =>
      .Error_Undefined ()))
  reads := .field .FeatureImpl :: spec.reads
  prog_reads x := P.prog_reads f spec x
  bti_reads l hl := List.mem_cons_of_mem _ (spec.bti_reads l hl)

end IsaWitness.Std.FeatureProgram
