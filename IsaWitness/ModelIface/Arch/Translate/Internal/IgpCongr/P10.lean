/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.Translate.Internal.IgpCongr.G2a
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.WKeep.Tactic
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
set_option hygiene false in
macro "wk_cached" : tactic => `(tactic| repeat' (first
    | (ev_head ArmFull.readReg; assumption)
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; assumption)
    | rl_heads IgpKeep.closed resolving wk_reg
    | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg;
        rw [IgpKeep.iff]; refine IsaWitness.Std.Kit.Closure.WKeep.writeRegW _ _ _ ?_; wk_reg)
    | (ev_head ArmFull.writeReg; unfold ArmFull.writeReg;
        rw [IgpKeep.iff]; refine IsaWitness.Std.Kit.Closure.WKeep.writeRegW _ _ _ ?_; wk_reg)
    | ev_known IgpKeepAuto
    | rl_prims IgpKeep.closed resolving wk_reg
    | (ev_unfold_head)
    | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem _root_.IgpKeepAuto.ArmFull.Functions.AArch64_S1TTWParamsEL10 :
    prop_stmt% @ArmFull.Functions.AArch64_S1TTWParamsEL10 @IgpKeep := by
  intro v
  unfold _root_.ArmFull.Functions.AArch64_S1TTWParamsEL10
  have r_TCR_EL1 : IgpKeep (readReg Register.TCR_EL1) := by write_keep_tac IgpKeep IgpKeepAuto
  have r_TCR2_EL1 : IgpKeep (readReg Register.TCR2_EL1) := by write_keep_tac IgpKeep IgpKeepAuto
  have r_SCTLR_EL1 : IgpKeep (readReg Register.SCTLR_EL1) := by write_keep_tac IgpKeep IgpKeepAuto
  have r_HCR_EL2 : IgpKeep (readReg Register.HCR_EL2) := by write_keep_tac IgpKeep IgpKeepAuto
  have r_SCTLR2_EL2 : IgpKeep (readReg Register.SCTLR2_EL2) := by write_keep_tac IgpKeep IgpKeepAuto
  have r_SCR_EL3 : IgpKeep (readReg Register.SCR_EL3) := by write_keep_tac IgpKeep IgpKeepAuto
  have r_PIR_EL1 : IgpKeep (readReg Register.PIR_EL1) := by write_keep_tac IgpKeep IgpKeepAuto
  have r_PIRE0_EL1 : IgpKeep (readReg Register.PIRE0_EL1) := by write_keep_tac IgpKeep IgpKeepAuto
  have r_MAIR_EL1 : IgpKeep (readReg Register.MAIR_EL1) := by write_keep_tac IgpKeep IgpKeepAuto
  have r_MAIR2_EL1 : IgpKeep (readReg Register.MAIR2_EL1) := by write_keep_tac IgpKeep IgpKeepAuto
  show IgpKeep _
  wk_cached
end IsaWitness.Std.Translate.IgpCongr
