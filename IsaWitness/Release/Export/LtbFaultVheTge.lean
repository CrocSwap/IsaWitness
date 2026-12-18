/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IsaWitness.Release.Export.LtbFaultVhe

/-!
# IsaWitness.Release.Export.LtbFaultVheTge

D2376 V2f-2b-2 (reviewer-2, D2157), split from `LtbFaultVhe` for the per-module time limit:
`HCR_EL2.TGE` and `HCR_EL2.E2H` are set at `stF` (VHE, as on GB10), so with `LtbFaultVhe.el2Enabled`
the routed level of its stage-1 fetch abort is EL2.

Deployment evidence (V2f (3), reviewer-2 CLOSED 2026-12-18): `stF`'s `HCR_EL2` is `0x488000038` =
`RW | TGE | E2H | AMO | IMO | FMO`, exactly GB10's kernel `HCR_HOST_VHE_FLAGS`
(`linux-headers-7.0.0-1019-nvidia/arch/arm64/include/asm/kvm_arm.h:106`, the running kernel), and
the root boot log (boss-agent `docs/oswitness/evidence/d-vhe-bootlog.txt`, current boot
2026-10-25) shows "All CPU(s) started at EL2" and "VHE mode initialized successfully". Caveat:
`HCR_HOST_VHE_FLAGS` is the kernel's base host value; feature bits it ORs in at run time (e.g.
API/APK/ATA) are not modelled here, and none is read by `abortTarget`, the EL20 regime or the
level conjuncts. If GB10 reboots, the boot-log evidence must be re-taken for the new boot.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model
open IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Release
open IsaWitness.Release.L6.L3A IsaWitness.ModelIface.Arch.L3A.Chain
open IsaWitness.Release.Export.LtbWitness (stC)
open IsaWitness.Release.Export.LtbFaultWitness (stF)

namespace IsaWitness.Release.Export.LtbFaultVheTge

/-- `HCR_EL2.TGE` and `HCR_EL2.E2H` are set at `stF` (VHE, the GB10 configuration). -/
theorem tge_e2h : (Register.HCR_EL2.get stF.regs).getLsbD 27 = true ∧
    (Register.HCR_EL2.get stF.regs).getLsbD 34 = true := by decide +kernel

/-- So the routed level of a stage-1 fetch abort taken from `stF`'s configuration is EL2. -/
theorem abortTarget_el2 : IsaWitness.Std.Exception.abortTarget
    (IsaWitness.Std.Regime.el2Enabled stF).1 ((Register.HCR_EL2.get stF.regs).getLsbD 27)
      false = 2#2 := by
  rw [IsaWitness.Release.Export.LtbFaultVhe.el2Enabled, tge_e2h.1]; rfl

end IsaWitness.Release.Export.LtbFaultVheTge
