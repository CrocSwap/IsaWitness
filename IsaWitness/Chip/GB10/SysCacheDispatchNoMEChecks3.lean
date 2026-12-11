/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SysCacheDispatch
public import IsaWitness.Chip.GB10.SystemNoMEFrame
public import IsaWitness.Chip.GB10.CacheInstructionNoME
import all IsaWitness.Chip.GB10.CacheInstructionNoME
import all IsaWitness.Chip.GB10.CacheMemZeroNoME
import all IsaWitness.Chip.GB10.SysCacheQueryNoME
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
import all IsaWitness.Std.Forms.AddSubShift.Core
import all IsaWitness.Chip.GB10.SystemNoMEFrame
import all IsaWitness.Chip.GB10.SysCacheDispatch
import all IsaWitness.Chip.GB10.SysDcZvaOutcome
import all IsaWitness.Chip.GB10.SystemTrapPhaseFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemPhaseFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
public import IsaWitness.Chip.GB10.SysCacheDispatchNoMECommon
import all IsaWitness.Chip.GB10.SysCacheDispatchNoMECommon

/-! Cache-maintenance NoME checks, part 3 of 3: check_dc_cgvadp, check_dc_cgdvadp, check_dc_civac, check_dc_cigvac, check_dc_cigdvac. -/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.Exception IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Chip.GB10.CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

private theorem check_dc_cgvadp : CheckedNoME (3#3, 7#4, 13#4, 3#3) := by
  intro rt s phase latch shape ops
  have el0 := ((cycleExecReady_iff s).1 phase).1.user.el0
  have hcr := shape.hcr
  have reached : NoMEAt s (DC_CGVADP_SysOpsWrite_6e93030bf0a27352 s.regs.PSTATE.EL 1#2 3#3 7#4 3#3 13#4 rt.toNat) := by
    unfold DC_CGVADP_SysOpsWrite_6e93030bf0a27352
    sys_cache_selected_nme_source s phase latch shape ops rt el0 hcr
  exact reached s rfl rfl

private theorem check_dc_cgdvadp : CheckedNoME (3#3, 7#4, 13#4, 5#3) := by
  intro rt s phase latch shape ops
  have el0 := ((cycleExecReady_iff s).1 phase).1.user.el0
  have hcr := shape.hcr
  have reached : NoMEAt s (DC_CGDVADP_SysOpsWrite_8e52ffae1d90dad3 s.regs.PSTATE.EL 1#2 3#3 7#4 5#3 13#4 rt.toNat) := by
    unfold DC_CGDVADP_SysOpsWrite_8e52ffae1d90dad3
    sys_cache_selected_nme_source s phase latch shape ops rt el0 hcr
  exact reached s rfl rfl

private theorem check_dc_civac : CheckedNoME (3#3, 7#4, 14#4, 1#3) := by
  intro rt s phase latch shape ops
  have el0 := ((cycleExecReady_iff s).1 phase).1.user.el0
  have hcr := shape.hcr
  have reached : NoMEAt s (DC_CIVAC_SysOpsWrite_aa1291714e4724c8 s.regs.PSTATE.EL 1#2 3#3 7#4 1#3 14#4 rt.toNat) := by
    unfold DC_CIVAC_SysOpsWrite_aa1291714e4724c8
    sys_cache_selected_nme_source s phase latch shape ops rt el0 hcr
  exact reached s rfl rfl

private theorem check_dc_cigvac : CheckedNoME (3#3, 7#4, 14#4, 3#3) := by
  intro rt s phase latch shape ops
  have el0 := ((cycleExecReady_iff s).1 phase).1.user.el0
  have hcr := shape.hcr
  have reached : NoMEAt s (DC_CIGVAC_SysOpsWrite_8404661bd642a412 s.regs.PSTATE.EL 1#2 3#3 7#4 3#3 14#4 rt.toNat) := by
    unfold DC_CIGVAC_SysOpsWrite_8404661bd642a412
    sys_cache_selected_nme_source s phase latch shape ops rt el0 hcr
  exact reached s rfl rfl

private theorem check_dc_cigdvac : CheckedNoME (3#3, 7#4, 14#4, 5#3) := by
  intro rt s phase latch shape ops
  have el0 := ((cycleExecReady_iff s).1 phase).1.user.el0
  have hcr := shape.hcr
  have reached : NoMEAt s (DC_CIGDVAC_SysOpsWrite_2ef9f271e7e2809f s.regs.PSTATE.EL 1#2 3#3 7#4 5#3 14#4 rt.toNat) := by
    unfold DC_CIGDVAC_SysOpsWrite_2ef9f271e7e2809f
    sys_cache_selected_nme_source s phase latch shape ops rt el0 hcr
  exact reached s rfl rfl

end IsaWitness.Chip.GB10.CacheMaintenance

end
