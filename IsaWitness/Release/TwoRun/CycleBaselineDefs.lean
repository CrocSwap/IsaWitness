/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.CycleFrame.Defs
public import IsaWitness.ModelIface.Step.Export.TwoRunCycleMidDefs
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run

public section
namespace IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std
open IsaWitness.ModelIface.Step.TwoRun
set_option autoImplicit false

/-- Baseline condition on `r₀`: `_EDSCR` already has `PipeAdv = 1` and bits `30:29` matching
`MDCCSR_EL0[30:29]`, so `userPrefix`'s `pipeReg.set ()` is a no-op on `_EDSCR`. -/
@[expose] def EdscrFixed (r : Regs) : Prop :=
  Register._EDSCR.get r = _update_EDSCR_Type_PipeAdv (Exception.edscrB r) 1#1

/-- Named list of registers written by the cycle frame (`userPrefix`, `userFetchAddr`, `userMid`,
`userEnd`, and decode `SEE`), coordinated with C6 (`tworun-f2b8`). -/
@[expose] def cycleFrameWrites : List Loc :=
  fetchAddrFp ++ midRestFp ++ condFp ++ CycleAmbient ++
    [.bBool .InGuardedPage, .field .BTypeNext, .pstate .BTYPE, .field ._PC, .bInt .SEE]

/-- Cycle-invariant system baseline: every location outside `cycleFrameWrites` (and outside EL0
user content GPRs/NZCV/SIMD) matches `r₀`, AND `EDSCR` bits below 25 (`STATUS`, `HDE`, `TDA`)
match `r₀`. -/
@[expose] def CycleSysBaseline (r₀ r : Regs) : Prop :=
  (∀ l : Loc, (∀ w ∈ cycleFrameWrites, w.overlaps l = false) →
    (∀ i : Fin 31, l ≠ .gpr i) → l ≠ .nzcv → (∀ i : Fin 32, l ≠ .z i ∧ l ≠ .vlow i) →
    (∀ i : Fin 16, l ≠ .p i) → l.copy r₀ r = r) ∧
  (∀ lo w : Nat, lo + w ≤ 25 →
    (Register._EDSCR.get r).extractLsb' lo w = (Register._EDSCR.get r₀).extractLsb' lo w)

end IsaWitness.Release.TwoRun
