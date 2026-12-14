/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.TagsChoice.S4a

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
set_option linter.unusedSectionVars false
open IsaWitness.Std.UserView.S4Proofs
set_option autoImplicit false
set_option Elab.async false

#prop_gen_stage ArmFull.Functions.AArch64_TranslateAddress
  IsaWitness.Std.UserView.S4Proofs.TcKeep
  IsaWitness.Std.UserView.S4Proofs.TcAuto 20 120 14 0 by tc_free
