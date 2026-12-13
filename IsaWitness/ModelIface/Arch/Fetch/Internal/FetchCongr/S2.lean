/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.Fetch.Internal.FetchCongr.S1

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep

set_option Elab.async false

namespace IsaWitness.Std.UserView.FetchCongrProof

#prop_gen ArmFull.Functions.TranslationRegime FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.AArch64_S1Enabled FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.EL2Enabled FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.HaveRME FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.AArch64_GetS1TTWParams FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.AArch64_HaveS1TG FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.AArch64_S1E0POEnabled FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.AArch64_S1MinTxSZ FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.AArch64_MaxTxSZ FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.S1ConstrainUnpredictableRESMAIR FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.AArch64_S1EPD FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.AArch64_S1TTBR FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.Have52BitPAExt FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.AArch64_PAMax FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.AArch64_PhysicalAddressSize FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.AArch64_S1DCacheEnabled FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.AArch64_S1ICacheEnabled FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.__IMPDEF_boolean FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.AArch64_BlocknTFaults FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto
#prop_gen ArmFull.Functions.CurrentSecurityState FetchKeep FetchKeepAuto by
  fetch_keep_tac FetchKeepAuto

end IsaWitness.Std.UserView.FetchCongrProof
