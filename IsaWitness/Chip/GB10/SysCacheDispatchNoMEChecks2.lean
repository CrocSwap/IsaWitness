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

/-! Cache-maintenance NoME checks, part 2 of 3: check_dc_cgdvac, check_dc_cvau, check_dc_cvap, check_dc_cgvap, check_dc_cgdvap, check_dc_cvadp. -/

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

private theorem check_dc_cgdvac : CheckedNoME (3#3, 7#4, 10#4, 5#3) := by
  intro rt s phase latch shape ops
  have el0 := ((cycleExecReady_iff s).1 phase).1.user.el0
  have hcr := shape.hcr
  have reached : NoMEAt s (DC_CGDVAC_SysOpsWrite_ec22b0e1f02114c3 s.regs.PSTATE.EL 1#2 3#3 7#4 5#3 10#4 rt.toNat) := by
    unfold DC_CGDVAC_SysOpsWrite_ec22b0e1f02114c3
    sys_cache_selected_nme_source s phase latch shape ops rt el0 hcr
  exact reached s rfl rfl

private theorem check_dc_cvau : CheckedNoME (3#3, 7#4, 11#4, 1#3) := by
  intro rt s phase latch shape ops
  have el0 := ((cycleExecReady_iff s).1 phase).1.user.el0
  have hcr := shape.hcr
  have reached : NoMEAt s (DC_CVAU_SysOpsWrite_994be56e554e4f7c s.regs.PSTATE.EL 1#2 3#3 7#4 1#3 11#4 rt.toNat) := by
    unfold DC_CVAU_SysOpsWrite_994be56e554e4f7c
    sys_cache_selected_nme_source s phase latch shape ops rt el0 hcr
  exact reached s rfl rfl

private theorem check_dc_cvap : CheckedNoME (3#3, 7#4, 12#4, 1#3) := by
  intro rt s phase latch shape ops
  have el0 := ((cycleExecReady_iff s).1 phase).1.user.el0
  have hcr := shape.hcr
  have reached : NoMEAt s (DC_CVAP_SysOpsWrite_6979d303ac43aa55 s.regs.PSTATE.EL 1#2 3#3 7#4 1#3 12#4 rt.toNat) := by
    unfold DC_CVAP_SysOpsWrite_6979d303ac43aa55
    sys_cache_selected_nme_source s phase latch shape ops rt el0 hcr
  exact reached s rfl rfl

private theorem check_dc_cgvap : CheckedNoME (3#3, 7#4, 12#4, 3#3) := by
  intro rt s phase latch shape ops
  have el0 := ((cycleExecReady_iff s).1 phase).1.user.el0
  have hcr := shape.hcr
  have reached : NoMEAt s (DC_CGVAP_SysOpsWrite_884677eb0934135e s.regs.PSTATE.EL 1#2 3#3 7#4 3#3 12#4 rt.toNat) := by
    unfold DC_CGVAP_SysOpsWrite_884677eb0934135e
    sys_cache_selected_nme_source s phase latch shape ops rt el0 hcr
  exact reached s rfl rfl

private theorem check_dc_cgdvap : CheckedNoME (3#3, 7#4, 12#4, 5#3) := by
  intro rt s phase latch shape ops
  have el0 := ((cycleExecReady_iff s).1 phase).1.user.el0
  have hcr := shape.hcr
  have reached : NoMEAt s (DC_CGDVAP_SysOpsWrite_341059a5c0ebf49f s.regs.PSTATE.EL 1#2 3#3 7#4 5#3 12#4 rt.toNat) := by
    unfold DC_CGDVAP_SysOpsWrite_341059a5c0ebf49f
    sys_cache_selected_nme_source s phase latch shape ops rt el0 hcr
  exact reached s rfl rfl

private theorem check_dc_cvadp : CheckedNoME (3#3, 7#4, 13#4, 1#3) := by
  intro rt s phase latch shape ops
  have el0 := ((cycleExecReady_iff s).1 phase).1.user.el0
  have hcr := shape.hcr
  have reached : NoMEAt s (DC_CVADP_SysOpsWrite_2fe8e7b346963113 s.regs.PSTATE.EL 1#2 3#3 7#4 1#3 13#4 rt.toNat) := by
    unfold DC_CVADP_SysOpsWrite_2fe8e7b346963113
    sys_cache_selected_nme_source s phase latch shape ops rt el0 hcr
  exact reached s rfl rfl

end IsaWitness.Chip.GB10.CacheMaintenance

end
