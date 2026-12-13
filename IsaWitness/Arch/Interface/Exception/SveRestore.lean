/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public section
noncomputable section

/-! Signed text (vocabulary.lean.txt, section IsaWitness.Std.Arch.Exception.Defs.SveRestore); body
  verbatim (D593). Re-rooted per NAMEMAP (D591/D592). -/

namespace IsaWitness.Std.Exception
open IsaWitness.Std
open IsaWitness.ModelIface.Model

def sveFp : Footprint :=
  (List.finRange 32).map .z ++ (List.finRange 16).map .p ++ [.field ._FFR, .field ._ZA]


end IsaWitness.Std.Exception
