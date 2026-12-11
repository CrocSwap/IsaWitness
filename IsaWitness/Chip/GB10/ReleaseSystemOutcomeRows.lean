/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MrsReadReleaseOutcome
import all IsaWitness.Chip.GB10.SysCacheReleaseNoME
public import IsaWitness.Chip.GB10.SysGcsOutcome
public import IsaWitness.Chip.GB10.SysRctxOutcome
public import IsaWitness.Chip.GB10.SysUndefinedOutcome
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.MsrAllRegisterOutcome
public import IsaWitness.Chip.GB10.MsrUnallocatedCrnOutcome
public import IsaWitness.Chip.GB10.MsrReadOnlyOutcome
public import IsaWitness.Chip.GB10.ReleaseOutcomeSelection
public import IsaWitness.Chip.GB10.MsrImmediateOutcome
import all IsaWitness.Chip.GB10.MsrImmediateOutcome

public section
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.SimdAccess
open IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Forms.SimdFpUnsigned (transferSize)
open IsaWitness.Chip IsaWitness.Std.Exception
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Kit.Core.ObservationFrame
open Forms.System.MsrImmediate

private noncomputable def msrImmediateRow : ReleaseOutcomeForm where
  form := form
  fields := Fields
  encode := encode
  side := fun real _ Extra x s =>
    SelectedExtraAt (real := real) Extra (encode x) s
  outcome := by
    intro real inst laws Extra x s ready phase latch chip word side
    dsimp only
    rw [← word]
    exact selectedExtraAt_combine (gb10_msrImmediate_selected (real := real) x s ready phase latch chip) side

end

open Sail ArmFull IsaWitness.Std

/-- MSR (register) covers every selector on the release VHE state. -/
noncomputable def releaseMsrRegisterRow : ReleaseOutcomeForm where
  form := Forms.System.Msr.form
  fields := Forms.System.Msr.Fields
  encode := Forms.System.Msr.encode
  side := fun real _ Extra x s =>
    VheWitnessShape s ∧ SelectedExtraAt (real := real) Extra (Forms.System.Msr.encode x) s
  outcome := by
    intro real inst _ Extra x s ready phase latch _ word side
    dsimp only
    rw [← word]
    have actual := gb10_msrRegister_outcome (real := real) x s ready phase latch side.1
    exact selectedExtraAt_combine ⟨actual.1, actual.2.2⟩ side.2


/-- MRS covers every selector and Rt at the selected release latch. -/
noncomputable def releaseMrsRegisterRow : ReleaseOutcomeForm where
  form := Forms.System.Mrs.form
  fields := Forms.System.Mrs.Fields
  encode := Forms.System.Mrs.encode
  side := fun real _ Extra x s =>
    (¬ MrsDirectSelector x → VheWitnessShape s) ∧
      SelectedExtraAt (real := real) Extra (Forms.System.Mrs.encode x) s
  outcome := by
    intro real inst _ Extra x s ready phase latch matched word side
    dsimp only
    rw [← word]
    have actual := gb10_mrs_release_outcome x s ready phase latch matched side.1
    exact selectedExtraAt_combine ⟨actual.1, actual.2.2⟩ side.2

section
open Sail.ConcurrencyInterfaceV1 ArmFull.Functions IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System IsaWitness.Chip

/-- SYS covers the full selector space at the release VHE latch with cache translation TLB off. -/
noncomputable def releaseSysRow : ReleaseOutcomeForm where
  form := Sys.form
  fields := Sys.Fields
  encode := Sys.encode
  side := fun real _ Extra x s =>
    VheWitnessShape s ∧ Gb10ScrGcsEnRes0 s ∧
      ((x.op1, x.crn, x.crm, x.op2) ∈ sysCacheKeys →
        vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs) ∧
          Register.__tlb_enabled.get s.regs = false) ∧
      SelectedExtraAt (real := real) Extra (Sys.encode x) s
  outcome := by
    intro real _ _ Extra x s ready phase latch _ word side
    dsimp only
    rw [← word]
    have outcome := gb10_sys_outcome_of_translation (real := real) x s ready phase latch side.1 side.2.1
      (fun h => ⟨cacheFaultsAtSysSee s side.1 phase (side.2.2.1 h).1 (side.2.2.1 h).2,
        cacheTagsAtSysSee s side.1 phase (side.2.2.1 h).1 (side.2.2.1 h).2⟩)
    exact selectedExtraAt_combine ⟨outcome.1, outcome.2.2⟩ side.2.2.2

end

noncomputable def releaseSystemOutcomeRows : List ReleaseOutcomeForm := [
  msrImmediateRow, releaseMsrRegisterRow, releaseMrsRegisterRow, releaseSysRow
]


/-- The six named EL0 register reads whose exact decoder exits have been proved. -/
noncomputable def releaseMrsRegisterKeyRow : ReleaseOutcomeForm where
  form := Forms.System.Mrs.form
  fields := Forms.System.Mrs.Fields
  encode := Forms.System.Mrs.encode
  side := fun real _ Extra x s =>
    (∃ reg : UserSysReg, Forms.System.Mrs.selector x = reg.key) ∧
      SelectedExtraAt (real := real) Extra (Forms.System.Mrs.encode x) s
  outcome := by
    intro real inst _ Extra x s ready phase latch matched word side
    dsimp only
    rw [← word]
    obtain ⟨reg, selected⟩ := side.1
    have actual := gb10_mrsKnownKey_selected (real := real) x s reg selected ready phase latch matched
    exact selectedExtraAt_combine ⟨actual.1, actual.2.2⟩ side.2

/-- Allocated SYS selectors whose actual EL0 execute path returns Undefined. -/
noncomputable def releaseSysUndefinedKeyRow : ReleaseOutcomeForm where
  form := Forms.System.Sys.form
  fields := Forms.System.Sys.Fields
  encode := Forms.System.Sys.encode
  side := fun real _ Extra x s =>
    (x.op1, x.crn, x.crm, x.op2) ∈ UserView.Decode.sysEl0UndefinedKeys ∧
      SelectedExtraAt (real := real) Extra (Forms.System.Sys.encode x) s
  outcome := by
    intro real inst _ Extra x s ready phase latch matched word side
    dsimp only
    rw [← word]
    have actual := gb10_sysUndefined_selected (real := real) x s side.1 ready phase latch matched
    exact selectedExtraAt_combine ⟨actual.1, actual.2.2⟩ side.2

/-- The nine selectors with checked register-write outcomes, for programs which
establish one of these exact keys for the fetched instruction. -/
noncomputable def releaseMsrRegisterKeyRow : ReleaseOutcomeForm where
  form := Forms.System.Msr.form
  fields := Forms.System.Msr.Fields
  encode := Forms.System.Msr.encode
  side := fun real _ Extra x s =>
    ((∃ reg : UserSysReg, Forms.System.Msr.selector x = reg.key) ∨
      (x.o0 = 1#1 ∧ x.crn = 12#4 ∧ x.crm = 0#4 ∧ x.op2 = 2#3 ∧
        (x.op1 = 0#3 ∨ x.op1 = 4#3 ∨ x.op1 = 6#3))) ∧
    SelectedExtraAt (real := real) Extra (Forms.System.Msr.encode x) s
  outcome := by
    intro real inst laws Extra x s ready phase latch matched word side
    dsimp only
    rw [← word]
    apply selectedExtraAt_combine _ side.2
    rcases side.1 with ⟨reg, selected⟩ | reset
    · cases writable : reg.writable with
      | true => exact gb10_msrKnownKey_selected x s reg selected writable ready phase latch matched
      | false => exact gb10_msrReadOnly_selected x s reg selected writable ready phase latch matched
    · exact gb10_msrReset_selected x s reset ready phase latch matched

/-- The eight unallocated op0 = 2 banks cover 8,192 selector keys, independently
of Rt. A program can use this row when its fetched MSR selects one of them. -/
noncomputable def releaseMsrUnallocatedCrnRow : ReleaseOutcomeForm where
  form := Forms.System.Msr.form
  fields := Forms.System.Msr.Fields
  encode := Forms.System.Msr.encode
  side := fun real _ Extra x s =>
    (x.o0 = 0#1 ∧ x.crn ∈ UserView.Decode.msrUnallocatedWriteCrns) ∧
      SelectedExtraAt (real := real) Extra (Forms.System.Msr.encode x) s
  outcome := by
    intro real inst _ Extra x s ready phase latch matched word side
    dsimp only
    rw [← word]
    have actual := gb10_msrUnallocatedCrn_selected (real := real) x s side.1.1 side.1.2 ready phase latch matched
    exact selectedExtraAt_combine ⟨actual.1, actual.2.2⟩ side.2


/-- At the four RCTX and two GCS selectors the checked decoder follows the
system-operation path. Only the GCS selectors use the release's SCR_EL3.GCSEn bit. -/
noncomputable def releaseSysRoutedKeyRow : ReleaseOutcomeForm where
  form := Forms.System.Sys.form
  fields := Forms.System.Sys.Fields
  encode := Forms.System.Sys.encode
  side := fun real _ Extra x s =>
    let key := (x.op1, x.crn, x.crm, x.op2)
    (key ∈ sysRctxKeys ∨ (key ∈ sysGcsKeys ∧ Gb10ScrGcsEnRes0 s)) ∧
      VheWitnessShape s ∧ SelectedExtraAt (real := real) Extra (Forms.System.Sys.encode x) s
  outcome := by
    intro real inst _ Extra x s ready phase latch _ word side
    dsimp only
    rw [← word]
    apply selectedExtraAt_combine _ side.2.2
    rcases side.1 with rctx | ⟨gcs, off⟩
    · have actual := gb10_sysRctx_selected (real := real) x s rctx ready phase latch side.2.1
      exact ⟨actual.1, actual.2.2⟩
    · have actual := gb10_sysGcs_selected (real := real) x s gcs ready phase latch side.2.1 off
      exact ⟨actual.1, actual.2.2⟩


end IsaWitness.Chip.GB10
end
