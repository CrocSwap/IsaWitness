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

/-! Cache-maintenance NoME checks, part 1 of 3: check_dc_zva, check_dc_gva, check_dc_gzva, check_ic_ivau, check_dc_cvac, check_dc_cgvac. -/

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

private theorem check_dc_zva : CheckedNoME (3#3, 7#4, 4#4, 1#3) := by
  intro rt s phase latch shape ops
  have el0 := ((cycleExecReady_iff s).1 phase).1.user.el0
  have hcr := shape.hcr
  have reached : NoMEAt s (DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc s.regs.PSTATE.EL 1#2 3#3 7#4 1#3 4#4 rt.toNat) := by
    unfold DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc
    sys_cache_selected_nme_source s phase latch shape ops rt el0 hcr
  exact reached s rfl rfl

private theorem check_dc_gva : CheckedNoME (3#3, 7#4, 4#4, 3#3) := by
  intro rt s phase latch shape ops
  have el0 := ((cycleExecReady_iff s).1 phase).1.user.el0
  have hcr := shape.hcr
  have reached : NoMEAt s (DC_GVA_SysOpsWrite_26c60f1734aa9835 s.regs.PSTATE.EL 1#2 3#3 7#4 3#3 4#4 rt.toNat) := by
    unfold DC_GVA_SysOpsWrite_26c60f1734aa9835
    sys_cache_selected_nme_source s phase latch shape ops rt el0 hcr
  exact reached s rfl rfl

private theorem check_dc_gzva : CheckedNoME (3#3, 7#4, 4#4, 4#3) := by
  intro rt s phase latch shape ops
  have el0 := ((cycleExecReady_iff s).1 phase).1.user.el0
  have hcr := shape.hcr
  have reached : NoMEAt s (DC_GZVA_SysOpsWrite_6a4bc458b38a36cd s.regs.PSTATE.EL 1#2 3#3 7#4 4#3 4#4 rt.toNat) := by
    unfold DC_GZVA_SysOpsWrite_6a4bc458b38a36cd
    sys_cache_selected_nme_source s phase latch shape ops rt el0 hcr
  exact reached s rfl rfl

private theorem check_ic_ivau : CheckedNoME (3#3, 7#4, 5#4, 1#3) := by
  intro rt s phase latch shape ops
  have el0 := ((cycleExecReady_iff s).1 phase).1.user.el0
  have hcr := shape.hcr
  have reached : NoMEAt s (IC_IVAU_SysOpsWrite_f40d5c6453a840a5 s.regs.PSTATE.EL 1#2 3#3 7#4 1#3 5#4 rt.toNat) := by
    unfold IC_IVAU_SysOpsWrite_f40d5c6453a840a5
    sys_cache_selected_nme_source s phase latch shape ops rt el0 hcr
  exact reached s rfl rfl

private theorem check_dc_cvac : CheckedNoME (3#3, 7#4, 10#4, 1#3) := by
  intro rt s phase latch shape ops
  have el0 := ((cycleExecReady_iff s).1 phase).1.user.el0
  have hcr := shape.hcr
  have reached : NoMEAt s (DC_CVAC_SysOpsWrite_a3e7839db596aa73 s.regs.PSTATE.EL 1#2 3#3 7#4 1#3 10#4 rt.toNat) := by
    unfold DC_CVAC_SysOpsWrite_a3e7839db596aa73
    sys_cache_selected_nme_source s phase latch shape ops rt el0 hcr
  exact reached s rfl rfl

private theorem check_dc_cgvac : CheckedNoME (3#3, 7#4, 10#4, 3#3) := by
  intro rt s phase latch shape ops
  have el0 := ((cycleExecReady_iff s).1 phase).1.user.el0
  have hcr := shape.hcr
  have reached : NoMEAt s (DC_CGVAC_SysOpsWrite_c31db9a0c232aa17 s.regs.PSTATE.EL 1#2 3#3 7#4 3#3 10#4 rt.toNat) := by
    unfold DC_CGVAC_SysOpsWrite_c31db9a0c232aa17
    sys_cache_selected_nme_source s phase latch shape ops rt el0 hcr
  exact reached s rfl rfl

end IsaWitness.Chip.GB10.CacheMaintenance

end
