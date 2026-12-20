/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunCallNodes
public import IsaWitness.Release.TwoRun.InScopeOwn
public import IsaWitness.Release.TwoRun.MemReadPProof

/-! What a memory call node needs of its state, from control facts of that state. The access
descriptor is the EL0 general-purpose one computed from the state's own registers, for any draw.
Nothing here refers to another state. -/

@[expose] public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.UserView IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.Impl.Mem (accGPR0)
namespace IsaWitness.Release.Export.TwoRunCallProfile
open IsaWitness.Release.Export.TwoRunCallNodes
set_option autoImplicit false

/-- The control facts of a state at which EL0 general-purpose data accesses run in the EL2&0
regime `c`. -/
structure Controls (s : State) (c : Cfg) : Prop where
  ready : CycleExecReady s
  off : Debug.Off s
  rme : featureAt s.regs .FEAT_RME = false
  nonsecure : Mem.security0 s.regs = .SS_NonSecure
  plain : Mem.tmeFlag s.regs = false
  regime : c.regime = .Regime_EL20
  stage1 : _get_SCTLR_EL2_Type_M (Register.SCTLR_EL2.get s.regs) = 1#1
  memory : MemPremises s
  little : runVal (BigEndian .AccessType_GPR) s = some false
  frame : ExecFrame s.regs

/-- Every descriptor a walk of `va` reads is present and outside the device pages. -/
def WalkPresent (s : State) (c : Cfg) (va : BitVec 64) : Prop :=
  ∀ ac : Access, ∀ a ∈ (translate c (memOf s) ac va).reads, ∀ i < 8,
    (s.mem.get? (a + i)).isSome ∧ (a + i) >>> 16 ≠ GIC_BASE.toNat ∧
      (a + i) >>> 16 ≠ UART_BASE.toNat

variable [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
variable {s : State} {c : Cfg} {va : BitVec 64} {n : Nat}

/-- The access is in scope. -/
theorem scope (ctl : Controls s c) (cfg : cfgAt s va = some c) (walk : WalkPresent s c va)
    (op : MemOp) (tc : Bool) (D : AccessDescriptor) :
    InScope s va (accGPR0 op false false tc D s.regs) c where
  cfg := cfg
  el0 := rfl
  nonsecure := ctl.nonsecure
  kind := .inl rfl
  plain := ⟨ctl.plain, rfl, rfl, rfl, rfl, rfl⟩
  s1on := by
    rw [ctl.regime, IsaWitness.Release.TwoRun.InScopeOwn.s1Enabled_el20, ctl.stage1]
    rfl
  execEL0 := ctl.ready.1.user.el0
  aarch64 := ctl.ready.1.user.aarch64
  aa64el0 := ctl.ready.1.user.aa64el0
  noA32 := ctl.ready.1.user.noAArch32Above
  curSS := by
    have e : (accGPR0 op false false tc D s.regs).ss = .SS_NonSecure := ctl.nonsecure
    rw [e]
    exact IsaWitness.Std.Leak.FetchND.V3.currentSecurity s ctl.ready ctl.nonsecure
  noSPE := ctl.off.speIdle
  debugQuiet := el0_scope_debug ctl.ready.1.user ctl.off ctl.rme ctl.nonsecure
  descMem := fun a ha => walk _ a ha

/-- A scalar or in-quantity pair access. -/
theorem profile (ctl : Controls s c) (cfg : cfgAt s va = some c) (walk : WalkPresent s c va)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (op : MemOp) (tc : Bool) (D : AccessDescriptor) :
    Profile s va n (accGPR0 op false false tc D s.regs) c :=
  ⟨scope ctl cfg walk op tc D, rfl, ctl.memory, width, quantity, ctl.little, ctl.ready,
    ctl.frame⟩

/-- A crossing pair access. -/
theorem cross (ctl : Controls s c) (cfg : cfgAt s va = some c) (walk : WalkPresent s c va)
    (width : n = 8 ∨ n = 16) (aligned : isAligned va (n / 2) = true)
    (crosses : ¬ inQuantity16 va n) (op : MemOp) (tc : Bool) (D : AccessDescriptor) :
    Cross s va n (accGPR0 op false false tc D s.regs) c :=
  ⟨scope ctl cfg walk op tc D, rfl, ctl.memory, width, aligned, crosses, ctl.little, ctl.ready,
    ctl.frame⟩

end IsaWitness.Release.Export.TwoRunCallProfile
end
