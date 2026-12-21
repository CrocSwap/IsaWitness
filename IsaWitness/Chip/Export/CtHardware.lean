/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.DeploymentProfile

@[expose] public section
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-!
Revision-specific evidence for the two physical r0p1 MIDRs. These are documentation
classifications. No firmware register value or timing guarantee follows from the table.

* Arm Cortex-X925 SDEN2864216 issue 13 §§5.3.9–10 pp.28–30
  https://developer.arm.com/documentation/109180/13-0/
  https://documentation-service.arm.com/static/6a7cf064ade024537d6238ac?token=
  arm3324334 and arm3692980 affect r0p0/p1, fixed r0p2. The latter establishes a
  loaded-value address prefetch engine. Its documented workaround disables the
  affected engine. Fixing the privilege bug alone would not establish absence.
* Arm Cortex-A725 SDEN2832921 issue 13 §5.3.9 pp.21–22, arm3456106 (r0p0/p1/p2, open)
  https://documentation-service.arm.com/static/6b210ba17235231c84ebd04e?token=#page=21
  Both SSBS notices concern writing zero. Arm prescribes SB after writes in
  privileged software and recommends hiding direct access from EL0.
* A725 TRM 107652_0001_04 §§8.5, 9, A.1.12, A.1.17, A.7.7
  https://documentation-service.arm.com/static/665741a0876c8d213b785bf5
  Describes load VA/PC, store VA and L2 VA/PC prediction. No explicit exclusion
  of additional loaded-value predictors. Bit 21 is the broad hardware PF disable.
* X925 TRM 102807_0001_05 §§8.5, A.1.16, A.5.4
  https://documentation-service.arm.com/static/665741bb876c8d213b78610b
  VA/PA prediction. Both auxiliary register sections allow reading
  S3_0_C15_C8_1 at EL1 subject to EL2 TIDCP trapping. Interpret bit 41
  only on X925 under arm3692980. A read is a snapshot, not retention evidence.
  Both TRMs describe DIT instruction timing. Neither supplies
  an engine-disable guarantee for DIT. Do not infer absence from silence.
-/

/-- Arm notice identifiers, indexed by the published erratum number. -/
inductive ArmErratum where
  | arm3324334
  | arm3456106
  | arm3692980
  deriving DecidableEq

inductive PrefetchEvidence where
  | loadedValueAddress (erratum : ArmErratum)
  | undocumented
  deriving DecidableEq

inductive PrefetchControl where
  | cpuactlr6El1Bit41Set
  | impCpuectlr2El1Bit21Set
  deriving DecidableEq

structure CtHardware where
  ssbsZeroSyncErratum : ArmErratum
  postWriteSB : Bool
  dataMemoryDependent : PrefetchEvidence
  ditDisableDocumented : Bool
  disableControl : PrefetchControl
  deriving DecidableEq

def ctHardware (midr : BitVec 64) : Option CtHardware :=
  if midr = 0x410fd851#64 then
    some ⟨.arm3324334, true, .loadedValueAddress .arm3692980, false, .cpuactlr6El1Bit41Set⟩
  else if midr = 0x410fd871#64 then
    some ⟨.arm3456106, true, .undocumented, false, .impCpuectlr2El1Bit21Set⟩
  else none

def ctHardwareAt (pe : Nat) := (physicalMidr pe).bind ctHardware

theorem ctHardwareCoverage :
    cpuIds.all (fun pe => (ctHardwareAt pe).any fun h =>
      h.postWriteSB && !h.ditDisableDocumented) = true := by decide

end IsaWitness.Chip.GB10
end
