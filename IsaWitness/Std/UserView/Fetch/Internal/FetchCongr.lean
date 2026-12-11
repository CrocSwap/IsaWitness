/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Translate.Internal.IgpCongr

@[expose] public section

/-! Translation and debug queries commute with the fetch prelude's two register writes.
The proof terms are generated from the model by the same closure as `IgpCongr`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std (State)

set_option Elab.async false

namespace IsaWitness.Std.UserView.FetchCongr
open IsaWitness.Std.Translate

write_keep BtypeKeep : Register.BTypeCompatible

#prop_gen ArmFull.Functions.TranslationRegime BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.AArch64_S1Enabled BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.EL2Enabled BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.HaveRME BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.AArch64_GetS1TTWParams BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.AArch64_HaveS1TG BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.AArch64_S1E0POEnabled BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.AArch64_S1MinTxSZ BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.AArch64_MaxTxSZ BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.S1ConstrainUnpredictableRESMAIR BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.AArch64_S1EPD BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.AArch64_S1TTBR BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.Have52BitPAExt BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.AArch64_PAMax BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.AArch64_PhysicalAddressSize BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.AArch64_S1DCacheEnabled BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.AArch64_S1ICacheEnabled BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.__IMPDEF_boolean BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.AArch64_BlocknTFaults BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto
#prop_gen ArmFull.Functions.CurrentSecurityState BtypeKeep BtypeAuto by write_keep_tac BtypeKeep BtypeAuto

write_keep StepKeep : Register.__InstructionStep

#prop_gen ArmFull.Functions.TranslationRegime StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.AArch64_S1Enabled StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.EL2Enabled StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.HaveRME StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.AArch64_GetS1TTWParams StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.AArch64_HaveS1TG StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.AArch64_S1E0POEnabled StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.AArch64_S1MinTxSZ StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.AArch64_MaxTxSZ StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.S1ConstrainUnpredictableRESMAIR StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.AArch64_S1EPD StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.AArch64_S1TTBR StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.Have52BitPAExt StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.AArch64_PAMax StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.AArch64_PhysicalAddressSize StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.AArch64_S1DCacheEnabled StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.AArch64_S1ICacheEnabled StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.__IMPDEF_boolean StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.AArch64_BlocknTFaults StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint StepKeep StepAuto by write_keep_tac StepKeep StepAuto
#prop_gen ArmFull.Functions.CurrentSecurityState StepKeep StepAuto by write_keep_tac StepKeep StepAuto

theorem runVal_write {α τ : Type} {r : RegisterRef Regs τ} {f : SailM α} (h : WKeep r f)
    (v : τ) (s : State) : runVal f (W r v s) = runVal f s := by
  have eqRun := run_eq r h v s
  change f (W r v s) = _ at eqRun
  unfold runVal
  rw [eqRun]
  cases f s <;> rfl

theorem cfgAt_Btype (s : State) (b : Bool) (va : BitVec 64) :
    cfgAt (W Register.BTypeCompatible b s) va = cfgAt s va := by
  unfold cfgAt
  simp only [runVal_write ((BtypeKeep.iff _).1 (BtypeAuto.ArmFull.Functions.TranslationRegime _)),
    runVal_write ((BtypeKeep.iff _).1 (BtypeAuto.ArmFull.Functions.AArch64_S1Enabled _ _)),
    runVal_write ((BtypeKeep.iff _).1 (BtypeAuto.ArmFull.Functions.EL2Enabled _)),
    runVal_write ((BtypeKeep.iff _).1 (BtypeAuto.ArmFull.Functions.HaveRME _)),
    runVal_write ((BtypeKeep.iff _).1 (BtypeAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)),
    runVal_write ((BtypeKeep.iff _).1 (BtypeAuto.ArmFull.Functions.AArch64_HaveS1TG _)),
    runVal_write ((BtypeKeep.iff _).1 (BtypeAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _)),
    runVal_write ((BtypeKeep.iff _).1 (BtypeAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _)),
    runVal_write ((BtypeKeep.iff _).1 (BtypeAuto.ArmFull.Functions.AArch64_MaxTxSZ _)),
    runVal_write ((BtypeKeep.iff _).1 (BtypeAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)),
    runVal_write ((BtypeKeep.iff _).1 (BtypeAuto.ArmFull.Functions.AArch64_S1EPD _ _)),
    runVal_write ((BtypeKeep.iff _).1 (BtypeAuto.ArmFull.Functions.AArch64_S1TTBR _ _)),
    runVal_write ((BtypeKeep.iff _).1 (BtypeAuto.ArmFull.Functions.Have52BitPAExt _)),
    runVal_write ((BtypeKeep.iff _).1 (BtypeAuto.ArmFull.Functions.AArch64_PAMax _)),
    runVal_write ((BtypeKeep.iff _).1 (BtypeAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)),
    runVal_write ((BtypeKeep.iff _).1 (BtypeAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _)),
    runVal_write ((BtypeKeep.iff _).1 (BtypeAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _)),
    runVal_write ((BtypeKeep.iff _).1 (BtypeAuto.ArmFull.Functions.__IMPDEF_boolean _)),
    runVal_write ((BtypeKeep.iff _).1 (BtypeAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _)),
    show Register.__tlb_enabled.get (W Register.BTypeCompatible b s).regs = Register.__tlb_enabled.get s.regs from rfl,
    show Register.TCR_EL1.get (W Register.BTypeCompatible b s).regs = Register.TCR_EL1.get s.regs from rfl,
    show Register.TCR_EL2.get (W Register.BTypeCompatible b s).regs = Register.TCR_EL2.get s.regs from rfl]


theorem cfgAt_Step (s : State) (b : Bool) (va : BitVec 64) :
    cfgAt (W Register.__InstructionStep b s) va = cfgAt s va := by
  unfold cfgAt
  simp only [runVal_write ((StepKeep.iff _).1 (StepAuto.ArmFull.Functions.TranslationRegime _)),
    runVal_write ((StepKeep.iff _).1 (StepAuto.ArmFull.Functions.AArch64_S1Enabled _ _)),
    runVal_write ((StepKeep.iff _).1 (StepAuto.ArmFull.Functions.EL2Enabled _)),
    runVal_write ((StepKeep.iff _).1 (StepAuto.ArmFull.Functions.HaveRME _)),
    runVal_write ((StepKeep.iff _).1 (StepAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)),
    runVal_write ((StepKeep.iff _).1 (StepAuto.ArmFull.Functions.AArch64_HaveS1TG _)),
    runVal_write ((StepKeep.iff _).1 (StepAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _)),
    runVal_write ((StepKeep.iff _).1 (StepAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _)),
    runVal_write ((StepKeep.iff _).1 (StepAuto.ArmFull.Functions.AArch64_MaxTxSZ _)),
    runVal_write ((StepKeep.iff _).1 (StepAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)),
    runVal_write ((StepKeep.iff _).1 (StepAuto.ArmFull.Functions.AArch64_S1EPD _ _)),
    runVal_write ((StepKeep.iff _).1 (StepAuto.ArmFull.Functions.AArch64_S1TTBR _ _)),
    runVal_write ((StepKeep.iff _).1 (StepAuto.ArmFull.Functions.Have52BitPAExt _)),
    runVal_write ((StepKeep.iff _).1 (StepAuto.ArmFull.Functions.AArch64_PAMax _)),
    runVal_write ((StepKeep.iff _).1 (StepAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)),
    runVal_write ((StepKeep.iff _).1 (StepAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _)),
    runVal_write ((StepKeep.iff _).1 (StepAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _)),
    runVal_write ((StepKeep.iff _).1 (StepAuto.ArmFull.Functions.__IMPDEF_boolean _)),
    runVal_write ((StepKeep.iff _).1 (StepAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _)),
    show Register.__tlb_enabled.get (W Register.__InstructionStep b s).regs = Register.__tlb_enabled.get s.regs from rfl,
    show Register.TCR_EL1.get (W Register.__InstructionStep b s).regs = Register.TCR_EL1.get s.regs from rfl,
    show Register.TCR_EL2.get (W Register.__InstructionStep b s).regs = Register.TCR_EL2.get s.regs from rfl]


theorem cfgAt_Igp (s : State) (b : Bool) (va : BitVec 64) :
    cfgAt (W Register.InGuardedPage b s) va = cfgAt s va := by
  unfold cfgAt
  simp only [runVal_write ((IgpCongr.IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.TranslationRegime _)),
    runVal_write ((IgpCongr.IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_S1Enabled _ _)),
    runVal_write ((IgpCongr.IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.EL2Enabled _)),
    runVal_write ((IgpCongr.IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.HaveRME _)),
    runVal_write ((IgpCongr.IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_GetS1TTWParams _ _ _)),
    runVal_write ((IgpCongr.IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_HaveS1TG _)),
    runVal_write ((IgpCongr.IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_S1E0POEnabled _ _)),
    runVal_write ((IgpCongr.IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_S1MinTxSZ _ _ _ _)),
    runVal_write ((IgpCongr.IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_MaxTxSZ _)),
    runVal_write ((IgpCongr.IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.S1ConstrainUnpredictableRESMAIR _ _)),
    runVal_write ((IgpCongr.IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_S1EPD _ _)),
    runVal_write ((IgpCongr.IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_S1TTBR _ _)),
    runVal_write ((IgpCongr.IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.Have52BitPAExt _)),
    runVal_write ((IgpCongr.IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_PAMax _)),
    runVal_write ((IgpCongr.IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_PhysicalAddressSize _ _ _)),
    runVal_write ((IgpCongr.IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_S1DCacheEnabled _)),
    runVal_write ((IgpCongr.IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_S1ICacheEnabled _)),
    runVal_write ((IgpCongr.IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.__IMPDEF_boolean _)),
    runVal_write ((IgpCongr.IgpKeep.iff _).1 (IgpKeepAuto.ArmFull.Functions.AArch64_BlocknTFaults _ _)),
    show Register.__tlb_enabled.get (W Register.InGuardedPage b s).regs = Register.__tlb_enabled.get s.regs from rfl,
    show Register.TCR_EL1.get (W Register.InGuardedPage b s).regs = Register.TCR_EL1.get s.regs from rfl,
    show Register.TCR_EL2.get (W Register.InGuardedPage b s).regs = Register.TCR_EL2.get s.regs from rfl]


end IsaWitness.Std.UserView.FetchCongr
