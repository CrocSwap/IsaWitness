/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3SysRegClose
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3TakenOutcome
import all IsaWitness.Std.Cycle.Proof.S3SysRegClose

/-!
# DISPRES-90 (decision 332): the V2 dispatch statement `SysRegDispatchOKV2`

`SysRegDispatchOK` (S3SysRegClose) asks for every `MRS` / `MSR` encoding. It is false on three encoding classes, which
the land theorem puts out of scope per program (signed word checks plus card SCOPE rows):
* `NotImpDefEnc` (decision 320): the IMPLEMENTATION DEFINED space, `op0 ∈ {01, 11}`, `CRn ∈ {C11, C15}` (`SysImpOut`,
  the signed premise `noImpDefSys`); `AArch64_UnallocatedSysRegAccess` throws `Error_ImplementationDefined` there.
* `NotPmuTempxtEnc` (decision 322, `MSR` only): the PMU writes whose pre-phase rewrites `tempxt`: `PMCR_EL0`,
  `PMCNTENSET_EL0`, `PMCNTENCLR_EL0`, `PMOVSCLR_EL0` (`op0 = 3, op1 = 3, CRn = 9, CRm = 12, op2 = 0..3`), `PMOVSSET_EL0`
  (`CRm = 14, op2 = 3`), `PMXEVTYPER_EL0` / `PMXEVCNTR_EL0` (`CRm = 13, op2 = 1, 2`), and `PMEVCNTR<n>_EL0` /
  `PMEVTYPER<n>_EL0` / `PMCCFILTR_EL0` (`CRn = 14, CRm = 8..15`).
* `NotGicTempxtEnc` (decision 335, `MSR` only): `ICC_BPR0_EL1`, `ICC_BPR1_EL1`, `ICC_CTLR_EL1`, `ICC_CTLR_EL3`; and
  decision 335 adds `PMINTENSET_EL1` / `PMINTENCLR_EL1` to `NotPmuTempxtEnc`.
* `NotDbgTempxtEnc` (decision 332, `MSR` only, lane-a3): the debug writes whose pre-phase rewrites `tempxt`:
  `op0 = 2, op1 = 0, CRn = 0, op2 = 5` (any `CRm`) and `op0 = 2, op1 = 0, CRn = 7, op2 = 6, CRm ∈ {8, 9}`.
New file only.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- Outside the IMPLEMENTATION DEFINED system-register space (decision 320; the signed `noImpDefSys`). -/
@[expose] abbrev NotImpDefEnc (op0 crn : Int) : Prop := SysImpOut op0 crn

/-- Not one of the PMU `MSR` encodings whose pre-phase rewrites `tempxt` (decision 322), nor `PMINTENSET_EL1` /
`PMINTENCLR_EL1` (3, 0, 9, 14, 1 / 2; decision 335: `X[t]` written before the EL0 trap). -/
def NotPmuTempxtEnc (op0 op1 crn crm op2 : Int) : Prop :=
  ¬ (op0 = 3 ∧ op1 = 3 ∧
      ((crn = 9 ∧ ((crm = 12 ∧ 0 ≤ op2 ∧ op2 ≤ 3) ∨ (crm = 14 ∧ op2 = 3) ∨ (crm = 13 ∧ (op2 = 1 ∨ op2 = 2)))) ∨
        (crn = 14 ∧ 8 ≤ crm ∧ crm ≤ 15))) ∧
  ¬ (op0 = 3 ∧ op1 = 0 ∧ crn = 9 ∧ crm = 14 ∧ (op2 = 1 ∨ op2 = 2))

/-- Not one of the GIC CPU-interface `MSR` encodings whose model writes `X[t]` before the EL0 trap (decision 335):
`ICC_BPR0_EL1` (3, 0, 12, 8, 3), `ICC_BPR1_EL1` (3, 0, 12, 12, 3), `ICC_CTLR_EL1` (3, 0, 12, 12, 4), `ICC_CTLR_EL3`
(3, 6, 12, 12, 4). -/
def NotGicTempxtEnc (op0 op1 crn crm op2 : Int) : Prop :=
  ¬ (op0 = 3 ∧ crn = 12 ∧
      ((op1 = 0 ∧ crm = 8 ∧ op2 = 3) ∨ (op1 = 0 ∧ crm = 12 ∧ (op2 = 3 ∨ op2 = 4)) ∨ (op1 = 6 ∧ crm = 12 ∧ op2 = 4)))

/-- Not one of the debug `MSR` encodings whose pre-phase rewrites `tempxt` (decision 332, lane-a3). -/
def NotDbgTempxtEnc (op0 op1 crn crm op2 : Int) : Prop :=
  ¬ (op0 = 2 ∧ op1 = 0 ∧ ((crn = 0 ∧ op2 = 5) ∨ (crn = 7 ∧ op2 = 6 ∧ (crm = 8 ∨ crm = 9))))

/-- The decoder's field ranges of a system-register encoding (`op0` 2 bits, `op1` 3, `CRn` 4, `CRm` 4, `op2` 3): the forms
pass `UInt` of bit slices. Premise of `SysRegDispatchOKV2` so that `integer_subrange` guards cannot alias (pipeline / ct-1:
`CRm = 24` reads as the `PMEVTYPER` block). -/
def EncRange (op0 op1 crn crm op2 : Int) : Prop :=
  (0 ≤ op0 ∧ op0 ≤ 3) ∧ (0 ≤ op1 ∧ op1 ≤ 7) ∧ (0 ≤ crn ∧ crn ≤ 15) ∧ (0 ≤ crm ∧ crm ≤ 15) ∧ (0 ≤ op2 ∧ op2 ≤ 7)

/-- **The V2 dispatch statement** (decision 332): `SysRegDispatchOK` on the in-scope encodings. -/
def SysRegDispatchOKV2 (W : Footprint) (sX : IsaWitness.Std.State) : Prop :=
  (∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → EncRange op0 op1 crn crm op2 → NotImpDefEnc op0 crn →
    SysGT W sX (AArch64_SysRegRead op0 op1 crn crm op2 t)) ∧
  (∀ op0 op1 crn crm op2 t : Int, 0 ≤ t ∧ t ≤ 31 → EncRange op0 op1 crn crm op2 → NotImpDefEnc op0 crn →
    NotPmuTempxtEnc op0 op1 crn crm op2 →
    NotDbgTempxtEnc op0 op1 crn crm op2 → NotGicTempxtEnc op0 op1 crn crm op2 →
    SysGT W sX (AArch64_SysRegWrite op0 op1 crn crm op2 t))

/-- The call-argument scope of the terminal `MRS` / `MSR` calls matching `SysRegDispatchOKV2`. -/
def SysRWScopeV2 : SysOp → Prop
  | .read op0 op1 crn crm op2 _ => EncRange op0 op1 crn crm op2 ∧ NotImpDefEnc op0 crn
  | .write op0 op1 crn crm op2 _ => EncRange op0 op1 crn crm op2 ∧ NotImpDefEnc op0 crn ∧ NotPmuTempxtEnc op0 op1 crn crm op2 ∧
      NotDbgTempxtEnc op0 op1 crn crm op2 ∧ NotGicTempxtEnc op0 op1 crn crm op2
  | _ => True

/-- V1 implies V2 (the V2 statement is weaker). -/
theorem sysRegDispatchOKV2_of_v1 {W : Footprint} {sX : IsaWitness.Std.State} (h : SysRegDispatchOK W sX) :
    SysRegDispatchOKV2 W sX :=
  ⟨fun op0 op1 crn crm op2 t ht _ _ => h.1 op0 op1 crn crm op2 t ht,
   fun op0 op1 crn crm op2 t ht _ _ _ _ _ => h.2 op0 op1 crn crm op2 t ht⟩

/-- **Gap 11R closer, V2**: `sysRegCallsT_gap` from the V2 statement and the V2 call scope. -/
theorem sysRegCallsT_gapV2 {W : Footprint} {sX u : IsaWitness.Std.State} (op : SysOp)
    (hT : PartTakenTerm (Call.sys op)) (hne : ∀ f o, op ≠ .writePState f o)
    (hI : ExecInvW W sX u) (hDisp : SysRegDispatchOKV2 W sX) (ht : SysRegTScope op) (hs : SysRWScopeV2 op) :
    RunOK2 (ExecW sX) (ExecW sX) (CallTaken W sX) ((Call.sys op).run u) := by
  cases op with
  | read op0 op1 crn crm op2 t =>
      exact runOK2_mono_exc (E2 := CallTaken W sX) (fun _ h => Or.inl h) (hDisp.1 op0 op1 crn crm op2 t ht hs.1 hs.2 u hI)
  | write op0 op1 crn crm op2 t =>
      exact runOK2_mono_exc (E2 := CallTaken W sX) (fun _ h => Or.inl h)
        (hDisp.2 op0 op1 crn crm op2 t ht hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 u hI)
  | writePState f o => exact absurd rfl (hne f o)
  | _ => exact absurd hT (by unfold PartTakenTerm; exact id)

/-- Negative controls: the excluded classes are non-empty (`PMOVSCLR_EL0`, `DBGBCR0_EL1`-class, an IMPDEF encoding). -/
theorem notPmuTempxtEnc_negctl : ¬ NotPmuTempxtEnc 3 3 9 12 3 := by unfold NotPmuTempxtEnc; omega
theorem notPmuTempxtEnc_negctl_pminten : ¬ NotPmuTempxtEnc 3 0 9 14 1 := by unfold NotPmuTempxtEnc; omega
theorem notGicTempxtEnc_negctl : ¬ NotGicTempxtEnc 3 6 12 12 4 := by unfold NotGicTempxtEnc; omega
theorem notDbgTempxtEnc_negctl : ¬ NotDbgTempxtEnc 2 0 0 0 5 := by unfold NotDbgTempxtEnc; omega
theorem notImpDefEnc_negctl : ¬ NotImpDefEnc 3 15 := by unfold NotImpDefEnc SysImpOut; decide
/-- Non-vacuity: an ordinary encoding (`TPIDR_EL0`: 3, 3, 13, 0, 2) is in scope. -/
theorem sysRWScopeV2_tpidr : SysRWScopeV2 (.write 3 3 13 0 2 0) := by
  refine ⟨by unfold EncRange; omega, by unfold NotImpDefEnc SysImpOut; decide, ?_, ?_, ?_⟩ <;>
    first | (unfold NotPmuTempxtEnc; omega) | (unfold NotDbgTempxtEnc; omega) | (unfold NotGicTempxtEnc; omega)

end

end IsaWitness.Std.Cycle.Proof
