/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public section
noncomputable section

/-! Signed text (vocabulary.lean.txt, section IsaWitness.Std.Arch.Fetch.FetchStmt); body verbatim
  (D593). Re-rooted per NAMEMAP (D591/D592). -/

namespace IsaWitness.Std.UserView
open IsaWitness.Std (State)
open IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model

/-- The access descriptor returned by the model's instruction fetch constructor. -/
noncomputable def ifetchAcc (s : State) : Option AccessDescriptor :=
  runVal (CreateAccDescIFetch ()) s


end IsaWitness.Std.UserView
