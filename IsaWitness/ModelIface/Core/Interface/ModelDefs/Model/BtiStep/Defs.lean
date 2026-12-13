/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Form
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Model.BtiStep.Defs` that ModelFacts
statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.BtiStep
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
/-- The registers the BTI check and the branch-target exception's address read. -/
@[expose]
def btiReads : List Loc :=
  [.bBool .InGuardedPage, .pstate .BTYPE, .field .BTypeCompatible, .bBitVec_32 ._EDSCR, .bBitVec_64
      .MDCCSR_EL0,
   .field ._PC]

/-- The execute of a family, as a program, with its read footprint. Data only: the model's execute
and the
equation relating it to `prog` are separate (`ExecEq`), so a spec never contains a model function.
-/
structure ExecSpec (F : Type) where
  prog : F → Prog
  reads : List Loc
  prog_reads : ∀ x, (prog x).Reads reads
  bti_reads : ∀ l ∈ btiReads, l ∈ reads

@[expose]
def seeFootprint : Footprint := [.bInt .SEE]

/-- The decode's draws, in order. -/
@[expose]
def bumps (ks : List Nat) (p : Prog) : Prog := ks.foldr Prog.bump p

@[expose]
noncomputable def bumpsState (ks : List Nat) (s : State) : State := ks.foldl (fun s k =>
    bumpState k s) s

end IsaWitness.Std.BtiStep
