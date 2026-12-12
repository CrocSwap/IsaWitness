/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SysRegPremises
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysEL3TrapsDefs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysPerfOffDefs
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenMdselr
import all IsaWitness.Std.Cycle.Proof.S3SysRegPremises

/-! # DISPRES W4: the dispatcher context `SysRegCtx` from the gap context

`SysGen.SysRegCtx W sX` bundles the premises a generator root lemma may take. All but one follow from the run
context `GapCtx W sX` plus the three facts every `sysRegCallsT` call site already has (`WriteFpOK W`,
`W.Pairwise Exception.Disj`, `sX.regs.PSTATE.nRW = 0#1`):
* `t3` (`EL3SysTrapsAt`): `el3SysTrap_of_gapCtx` for each admitted class `ec ∈ {24, 25, 29}`;
* `perf` (`PerfOffAt`): `perfOffAt_of_gapCtx` (from `S3Hyp.pmuUserOff`);
* `dbg`: the census readiness atoms at the pre-decode state (`censusReady_of_gapCtx`);
* `dbgW`: `dbgCfgLocs` is disjoint from the gap footprint bound (`noOverlap_of_gapCtx`, a closed check).
`spm` (`SpmOffAt`) is passed through: `S3Hyp` has no `MDSCR_EL1.EnSPM` field (the release card states
`FEAT_SPMU = false ∨ EnSPM = 0`), so it is the one context premise left. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

/-- `EL3SysTrapsAt` from the gap context. -/
theorem el3SysTrapsAt_of_gapCtx {W : Footprint} {sX : State} (hC : GapCtx W sX) (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) : EL3SysTrapsAt W sX := by
  unfold EL3SysTrapsAt
  intro t e hI he
  cases e <;> simp only [EL3SysTrap] at he
  obtain ⟨rfl, hec⟩ := he
  exact el3SysTrap_of_gapCtx hC hFp ha64 hI _ hec

/-- **W4**: the dispatcher context from the gap context, the footprint facts and `SpmOffAt`. -/
theorem sysRegCtx_of_gapCtx {W : Footprint} {sX : State} (hC : GapCtx W sX) (hFp : WriteFpOK W)
    (hwd : W.Pairwise Exception.Disj) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hspm : SpmOffAt W sX) :
    SysRegCtx W sX where
  fp := hFp
  a64 := ha64
  wd := hwd
  t3 := el3SysTrapsAt_of_gapCtx hC hFp ha64
  perf := by unfold PerfOffAt; exact perfOffAt_of_gapCtx hC
  spm := hspm
  dbg := (censusReady_of_gapCtx hC).debugResources
  dbgW := noOverlap_of_gapCtx hC (by unfold dbgCfgLocs gapFpBound; decide +kernel)

end

end IsaWitness.Std.Cycle.Proof.SysGen
