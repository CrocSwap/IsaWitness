/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.UserView.El0ReleaseQueries
public import IsaWitness.ModelIface.Step.Export.L6FetchPayload

/-!
# `ModelIface.Step.TwoRun.InScopeOwn`: an EL2&0 translation's `InScope` at a new state

`InScope s va acc c` moves to `t` when `t` has `s`'s configuration at `va`, the same `SCTLR_EL2`
and the same memory, and `t` is itself ready at non-secure EL0 (`security0`) with debug and profiling off
(`CycleExecReady`, `Debug.Off`, no RME): the register queries of `InScope` (stage-1 enable,
security state, debug routing and halting) are answered at `t` from `t`'s own facts.
-/

@[expose] public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.UserView
namespace IsaWitness.ModelIface.Step.TwoRun.InScopeOwn
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]

omit [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Step.StepFacts] in
theorem s1Enabled_el20 (k : AccessType) (s : State) :
    runVal (AArch64_S1Enabled .Regime_EL20 k) s =
      some (_get_SCTLR_EL2_Type_M (Register.SCTLR_EL2.get s.regs) == 1#1) := rfl

theorem inScope_of_own {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (hI : InScope s va acc c) (hc : cfgAt t va = cfgAt s va) (hreg : c.regime = .Regime_EL20)
    (hsc : Register.SCTLR_EL2.get t.regs = Register.SCTLR_EL2.get s.regs)
    (hm : t.mem = s.mem) (hx : CycleExecReady t) (hoff : Debug.Off t)
    (hrme : featureAt t.regs .FEAT_RME = false) (hns : Mem.security0 t.regs = .SS_NonSecure) :
    InScope t va acc c := by
  have hmo : memOf t = memOf s := by unfold memOf; rw [hm]
  have hs1 := hI.s1on
  rw [hreg, s1Enabled_el20] at hs1
  refine ⟨hc.trans hI.cfg, hI.el0, hI.nonsecure, hI.kind, hI.plain, ?_, hx.1.user.el0,
    hx.1.user.aarch64, hx.1.user.aa64el0, hx.1.user.noAArch32Above, ?_, hoff.speIdle,
    el0_scope_debug hx.1.user hoff hrme hns, ?_⟩
  · rw [hreg, s1Enabled_el20, hsc]; exact hs1
  · rw [hI.nonsecure]
    exact IsaWitness.Std.Leak.FetchND.V3.currentSecurity t hx hns
  · intro a ha i hi
    rw [hmo] at ha
    rw [hm]
    exact hI.descMem a ha i hi

end IsaWitness.ModelIface.Step.TwoRun.InScopeOwn
