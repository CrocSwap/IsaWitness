/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public section
noncomputable section

/-! Signed text (vocabulary.lean.txt, section IsaWitness.Std.Arch.Memory.Defs.StoreStmt); body
  verbatim (D593). Re-rooted per NAMEMAP (D591/D592). -/

namespace IsaWitness.Std.Mem.Store
open IsaWitness.Std.Mem
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate

/-- The machine premises shared by S1-S3 (GB10 values in the module doc). -/
structure MemPremises (s : State) : Prop where
  lse2 : featureAt s.regs .FEAT_LSE2 = true
  noMTE2 : featureAt s.regs .FEAT_MTE2 = false
  noAlignCheck : runVal (AlignmentEnforced ()) s = some false


end IsaWitness.Std.Mem.Store
