/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.VheWitness

@[expose] public section

/-!
# GB10 EL0 performance-monitor access witness

A read-only GB10 capture on 2026-12-05 UTC returned `7.0.0-1019-nvidia` from
`uname -r` and `0` from `/proc/sys/kernel/perf_user_access`. The model
deployment state has PMUSERENR_EL0 cleared, as required by the Linux PMU
driver's disabled user-access path.

[Linux arm64 sysctl documentation](https://docs.kernel.org/admin-guide/sysctl/kernel.html#perf-user-access-arm64-and-riscv-only)
[Linux v7.0 PMUv3 driver](https://github.com/torvalds/linux/blob/v7.0/drivers/perf/arm_pmuv3.c#L724-L795)
-/

open ArmFull IsaWitness.Std

namespace IsaWitness.Chip.GB10

set_option autoImplicit false

/-- The existing VHE deployment state has the disabled PMUSERENR_EL0 value. -/
theorem vheWitness_pmuserenr (see : Int) :
    Register.PMUSERENR_EL0.get (vheWitness see).regs = 0#64 := by
  rfl

theorem vheWitness_perfUserAccessOff (see : Int) : PerfUserAccessOff (vheWitness see) := by
  unfold PerfUserAccessOff
  rw [vheWitness_pmuserenr]
  rfl

theorem gb10_perfUserAccessOff_inhabited : ∃ s, PerfUserAccessOff s :=
  ⟨vheWitness (-1), vheWitness_perfUserAccessOff (-1)⟩


end IsaWitness.Chip.GB10
