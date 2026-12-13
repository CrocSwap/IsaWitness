/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.Translate.Internal.IgpCongr.Rest1
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.InstTactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Translate.Equiv

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Translation queries are unchanged by S1Translate's `InGuardedPage` write

S1Translate records the guarded-page bit (`s'.regs = Register.InGuardedPage.set g s.regs`). Every
query the
translation re-evaluates afterwards (regime, stage-1 enables, TTW parameters, TxSZ / PA-size bounds,
cache
enables, debug-exception queries, security state) commutes with that write:
`IgpKeepAuto.ArmFull.Functions.f`
proves `IgpKeep (f args)`, i.e. `f args {s with regs := InGuardedPage.set g s.regs}` is `f args s`
with the
write applied to its final state. `runVal_igp` turns that into value equality. The lemmas are
generated
(`Kit.Closure.WKeep`, `#prop_gen`), callees included; nothing here is driven or hand-proved.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep

set_option Elab.async false

namespace IsaWitness.Std.Translate.IgpCongr
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
include hIgp
#prop_gen ArmFull.Functions.AArch64_S1TTBR IgpKeep IgpKeepAuto by
    write_keep_inst_tac IgpKeep IgpKeepAuto
#prop_gen ArmFull.Functions.Have52BitPAExt IgpKeep IgpKeepAuto by
    write_keep_inst_tac IgpKeep IgpKeepAuto
#prop_gen ArmFull.Functions.AArch64_PAMax IgpKeep IgpKeepAuto by
    write_keep_inst_tac IgpKeep IgpKeepAuto
#prop_gen ArmFull.Functions.AArch64_PhysicalAddressSize IgpKeep IgpKeepAuto by
    write_keep_inst_tac IgpKeep IgpKeepAuto
#prop_gen ArmFull.Functions.AArch64_S1DCacheEnabled IgpKeep IgpKeepAuto by
    write_keep_inst_tac IgpKeep IgpKeepAuto
#prop_gen ArmFull.Functions.AArch64_S1ICacheEnabled IgpKeep IgpKeepAuto by
    write_keep_inst_tac IgpKeep IgpKeepAuto
#prop_gen ArmFull.Functions.__IMPDEF_boolean IgpKeep IgpKeepAuto by
    write_keep_inst_tac IgpKeep IgpKeepAuto
#prop_gen ArmFull.Functions.AArch64_BlocknTFaults IgpKeep IgpKeepAuto by
    write_keep_inst_tac IgpKeep IgpKeepAuto
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions IgpKeep IgpKeepAuto by
    write_keep_inst_tac IgpKeep IgpKeepAuto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint IgpKeep IgpKeepAuto by
    write_keep_inst_tac IgpKeep IgpKeepAuto
#prop_gen ArmFull.Functions.CurrentSecurityState IgpKeep IgpKeepAuto by
    write_keep_inst_tac IgpKeep IgpKeepAuto

end IsaWitness.Std.Translate.IgpCongr
