/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.L6ZScope

/-! # `ModelIface.Step.Export.GprScope`: writes of `X2` and `X3` keep `InScope`

The model functions `InScope` runs (`AArch64_S1Enabled`, `CurrentSecurityState`,
`AArch64_GenerateDebugExceptions`, `HaltOnBreakpointOrWatchpoint`) read neither `X2` nor `X3`
(`write_keep`), so writing either keeps `InScope` when the configuration is kept (the pattern of
`L6ZScope.inScope_Z`). `W_R2`, `W_R3`: the register write is `writeX64`. Used by the LDP
witness (`ldp x2, x3, [x1]`), whose `Y` must survive both destination writes. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace IsaWitness.ModelIface.Step.Export.GprScope

write_keep X2Keep : Register.R2
write_keep X3Keep : Register.R3

#prop_gen ArmFull.Functions.AArch64_S1Enabled X2Keep X2Auto by
  write_keep_inst_tac X2Keep X2Auto
#prop_gen ArmFull.Functions.CurrentSecurityState X2Keep X2Auto by
  write_keep_inst_tac X2Keep X2Auto
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions X2Keep X2Auto by
  write_keep_inst_tac X2Keep X2Auto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint X2Keep X2Auto by
  write_keep_inst_tac X2Keep X2Auto
#prop_gen ArmFull.Functions.AArch64_S1Enabled X3Keep X3Auto by
  write_keep_inst_tac X3Keep X3Auto
#prop_gen ArmFull.Functions.CurrentSecurityState X3Keep X3Auto by
  write_keep_inst_tac X3Keep X3Auto
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions X3Keep X3Auto by
  write_keep_inst_tac X3Keep X3Auto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint X3Keep X3Auto by
  write_keep_inst_tac X3Keep X3Auto

theorem inScope_X2 {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (v : BitVec 64)
    (hcfg : cfgAt (W Register.R2 v s) va = cfgAt s va)
    (hs : InScope s va acc c) : InScope (W Register.R2 v s) va acc c := by
  refine {
    cfg := hcfg.trans hs.cfg
    el0 := hs.el0
    nonsecure := hs.nonsecure
    kind := hs.kind
    plain := hs.plain
    s1on := by
      simpa only [IsaWitness.Std.UserView.CycleAddress.runVal_write
        ((X2Keep.iff _).1 (X2Auto.ArmFull.Functions.AArch64_S1Enabled _ _))] using hs.s1on
    execEL0 := hs.execEL0
    aarch64 := hs.aarch64
    aa64el0 := hs.aa64el0
    noA32 := hs.noA32
    curSS := by
      simpa only [IsaWitness.Std.UserView.CycleAddress.runVal_write
        ((X2Keep.iff _).1 (X2Auto.ArmFull.Functions.CurrentSecurityState _))] using hs.curSS
    noSPE := hs.noSPE
    debugQuiet := by
      rw [IsaWitness.Std.UserView.CycleAddress.runVal_write
        ((X2Keep.iff _).1 (X2Auto.ArmFull.Functions.AArch64_GenerateDebugExceptions _)),
        IsaWitness.Std.UserView.CycleAddress.runVal_write
        ((X2Keep.iff _).1 (X2Auto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _))]
      exact hs.debugQuiet
    descMem := hs.descMem }

theorem W_R2 (v : BitVec 64) (s : State) :
    W Register.R2 v s =
      { s with regs := IsaWitness.Std.Forms.AddSubShift.writeX64 2#5 v s.regs } := by
  unfold W IsaWitness.Std.Forms.AddSubShift.writeX64
  simp [Register.R2, Vector.setIfInBounds, Array.setIfInBounds]

theorem inScope_X3 {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (v : BitVec 64)
    (hcfg : cfgAt (W Register.R3 v s) va = cfgAt s va)
    (hs : InScope s va acc c) : InScope (W Register.R3 v s) va acc c := by
  refine {
    cfg := hcfg.trans hs.cfg
    el0 := hs.el0
    nonsecure := hs.nonsecure
    kind := hs.kind
    plain := hs.plain
    s1on := by
      simpa only [IsaWitness.Std.UserView.CycleAddress.runVal_write
        ((X3Keep.iff _).1 (X3Auto.ArmFull.Functions.AArch64_S1Enabled _ _))] using hs.s1on
    execEL0 := hs.execEL0
    aarch64 := hs.aarch64
    aa64el0 := hs.aa64el0
    noA32 := hs.noA32
    curSS := by
      simpa only [IsaWitness.Std.UserView.CycleAddress.runVal_write
        ((X3Keep.iff _).1 (X3Auto.ArmFull.Functions.CurrentSecurityState _))] using hs.curSS
    noSPE := hs.noSPE
    debugQuiet := by
      rw [IsaWitness.Std.UserView.CycleAddress.runVal_write
        ((X3Keep.iff _).1 (X3Auto.ArmFull.Functions.AArch64_GenerateDebugExceptions _)),
        IsaWitness.Std.UserView.CycleAddress.runVal_write
        ((X3Keep.iff _).1 (X3Auto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _))]
      exact hs.debugQuiet
    descMem := hs.descMem }

theorem W_R3 (v : BitVec 64) (s : State) :
    W Register.R3 v s =
      { s with regs := IsaWitness.Std.Forms.AddSubShift.writeX64 3#5 v s.regs } := by
  unfold W IsaWitness.Std.Forms.AddSubShift.writeX64
  simp [Register.R3, Vector.setIfInBounds, Array.setIfInBounds]

end IsaWitness.ModelIface.Step.Export.GprScope
