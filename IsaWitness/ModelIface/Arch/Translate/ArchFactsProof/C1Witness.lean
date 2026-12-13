/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.Basic

/-!
# C1 witness and negative control (concrete states)

A concrete EL0 AArch64 state whose current instruction is `MRS X0, ID_AA64ISAR0_EL1`
(`S3_0_C0_C6_0`), with and
without FEAT_IDST. Checked by the kernel.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std.Translate

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

namespace IsaWitness.Std.ArchFacts.C1Witness
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

omit hMF in
/-- EL0 (the default PSTATE), FEAT_IDST as given (feature index 109), current instruction `MRS X0,
  S3_0_C0_C6_0`. -/
private noncomputable def regsC1 (idst : Bool) : Regs :=
  Register.FeatureImpl.set ((default : Regs).FeatureImpl.set 109 idst (by decide)) <|
  Register.__ThisInstr.set (mrsIdWord 6#3 0#3 0#5) default

omit hMF in
private noncomputable def stC1 (idst : Bool) : State :=
    { (default : State) with regs := regsC1 idst }

private theorem stC1_hyps (idst : Bool) :
    (stC1 idst).regs.PSTATE.EL = 0#2 ∧ (stC1 idst).regs.PSTATE.nRW = 0#1 ∧
    featureAt (stC1 idst).regs .FEAT_IDST = idst ∧ featureAt (stC1 idst).regs .FEAT_AA32EL2 = false
        ∧
    runVal (EL2Enabled ()) (stC1 idst) = some false ∧
    runVal (HaveEL (el0TrapTarget false (Register.HCR_EL2.get (stC1 idst).regs))) (stC1 idst) = some
        true ∧
    Register.__ThisInstr.get (stC1 idst).regs = mrsIdWord 6#3 0#3 0#5 := by
  cases idst <;> decide +kernel

/-- C1 satisfiability. -/
theorem idRegMrsTrap_sat : IdRegMrsTrap_sat := by
  obtain ⟨h1, h2, h3, h0, h4, h5, h6⟩ := stC1_hyps true
  exact ⟨stC1 true, 6#3, 0#3, 0#5, false, h1, h2, h3, h0, h4, h5, h6⟩

private theorem sysRegRead_noIdst_undefined :
    (match AArch64_SysRegRead 3 0 0 6 0 0 (stC1 false) with
     | .error (.User (.Error_Undefined ())) _ => true
     | _ => false) = true := by
  decide +kernel

/-- C1 negative control: without FEAT_IDST the same read is UNDEFINED. -/
theorem idRegMrsTrap_needsIdst : IdRegMrsTrap_needsIdst := by
  obtain ⟨h1, h2, h3, h0, h4, h5, h6⟩ := stC1_hyps false
  refine ⟨stC1 false, 6#3, 0#3, 0#5, false, h1, h2, h3, h0, h4, h5, h6, ?_⟩
  have h := sysRegRead_noIdst_undefined
  split at h
  · next s' heq => exact ⟨s', heq⟩
  · exact absurd h (by decide)

end IsaWitness.Std.ArchFacts.C1Witness
