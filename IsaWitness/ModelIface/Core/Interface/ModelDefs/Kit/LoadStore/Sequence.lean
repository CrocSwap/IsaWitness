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
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Core [F] (D617, H6): the definitions of v10 `IsaWitness.Std.Kit.LoadStore.Sequence` that
ModelFacts statements mention
(closure), verbatim; split out by splitDefs.py. The theorems stay in `Core.P` beside them. -/

namespace IsaWitness.Std.Prog
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
def thenProg (first next : Prog) : Prog :=
  match first with
  | .done => next
  | .setRegs g fp p => .setRegs g fp (p.thenProg next)
  | .bump site p => .bump site (p.thenProg next)
  | .skip sites p => .skip sites (p.thenProg next)
  | .peek read p => .peek read (fun a => (p a).thenProg next)
  | .choose site generator p => .choose site generator (fun a => (p a).thenProg next)
  | .test cond yes no => .test cond (yes.thenProg next) (no.thenProg next)
  | .call invoke p => .call invoke (fun a => (p a).thenProg next)
  | .raise e => .raise e

end IsaWitness.Std.Prog
