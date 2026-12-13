/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.FetchCongr.S0

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep

set_option Elab.async false

namespace IsaWitness.Std.UserView.FetchCongrProof

#prop_gen_slice ArmFull.Functions.AArch64_GetS1TTWParams FetchKeep FetchKeepAuto 120 250 by
  fetch_keep_tac FetchKeepAuto

end IsaWitness.Std.UserView.FetchCongrProof
