/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunCallNodes
public import IsaWitness.Release.TwoRun.InScopeOwn
public import IsaWitness.Release.TwoRun.MemReadPProof
public import IsaWitness.ModelIface.Step.Export.GprsScope
public import IsaWitness.ModelIface.Step.Export.RetWriteKeep
public import IsaWitness.ModelIface.Arch.LoadStore.Pair

/-! What a memory call node needs of its state, from control facts of that state. The access
descriptor is the EL0 general-purpose one computed from the state's own registers, for any draw.
Nothing here refers to another state. -/

@[expose] public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.UserView IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.Impl.Mem (accGPR0)
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Exception.Drive (Same)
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
  little : IsaWitness.Std.LdstKit.bigEnd s.regs = false
  frame : ExecFrame s.regs

/-- Every descriptor a walk of `va` reads is present and outside the device pages. -/
def WalkPresent (s : State) (c : Cfg) (va : BitVec 64) : Prop :=
  ∀ ac : Access, ∀ a ∈ (translate c (memOf s) ac va).reads, ∀ i < 8,
    (s.mem.get? (a + i)).isSome ∧ (a + i) >>> 16 ≠ GIC_BASE.toNat ∧
      (a + i) >>> 16 ≠ UART_BASE.toNat

variable [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
variable {s : State} {c : Cfg} {va : BitVec 64} {n : Nat}

/-- Data accesses are little-endian. -/
theorem Controls.littleRun (ctl : Controls s c) :
    runVal (BigEndian .AccessType_GPR) s = some false := by
  unfold runVal
  rw [IsaWitness.Std.LdstKit.bigEndian_run s ctl.ready.1.user.el0 ctl.ready.1.user.aarch64
    ctl.ready.1.user.noAArch32Above ctl.ready.1.user.aa64el0, ctl.little]

/-- The decoder's `SEE` write keeps the control facts. -/
theorem Controls.see (ctl : Controls s c) (see : Int) : Controls (W Register.SEE see s) c where
  ready := ⟨IsaWitness.ModelIface.Step.Export.GprsScope.stepReady_See s see ctl.ready.1,
    ctl.ready.2⟩
  off := SeeScope.off_See see ctl.off
  rme := ctl.rme
  nonsecure := ctl.nonsecure
  plain := ctl.plain
  regime := ctl.regime
  stage1 := ctl.stage1
  memory := SeeScope.memPremises_See see ctl.memory
  little := ctl.little
  frame := ctl.frame

/-- A state with the same registers, memory, tags and events keeps the control facts. -/
theorem Controls.same {t : State} (ctl : Controls s c) (same : Same s t) : Controls t c := by
  obtain ⟨r, m, g, e⟩ := same
  have answers {α : Type} {q : SailM α} {v : α} (h : Debug.Answers q s v) :
      Debug.Answers q t v := fun u hu => h u ⟨hu.1.trans r, hu.2.1.trans m, hu.2.2.1.trans g,
    hu.2.2.2.trans e⟩
  obtain ⟨word, edscr, hde, tda, status⟩ := ctl.off.noHalt.edscr
  refine {
    ready := ⟨IsaWitness.Export.RetWriteKeep.stepReady_same_regs r ctl.ready.1,
      by rw [r]; exact ctl.ready.2⟩
    off := ⟨by rw [r]; exact ctl.off.mdscr,
      ⟨⟨word, answers edscr, hde, tda, status⟩, answers ctl.off.noHalt.edeccr,
        by rw [r]; exact ctl.off.noHalt.edecr⟩,
      answers ctl.off.speOff, by rw [r]; exact ctl.off.speIdle,
      by rw [r]; exact answers ctl.off.brbeOff⟩
    rme := by rw [r]; exact ctl.rme
    nonsecure := by rw [r]; exact ctl.nonsecure
    plain := by rw [r]; exact ctl.plain
    regime := ctl.regime
    stage1 := by rw [r]; exact ctl.stage1
    memory := ⟨by rw [r]; exact ctl.memory.lse2, by rw [r]; exact ctl.memory.noMTE2,
      (runVal_regs (alignmentEnforced_det s ctl.ready.1.user.el0) r).trans
        ctl.memory.noAlignCheck⟩
    little := by rw [r]; exact ctl.little
    frame := by rw [r]; exact ctl.frame }

/-- The control facts at the state a memory call of an access program runs from: the decoder
input after its `SEE` write, with only the occurrence counters advanced. -/
theorem Controls.atCall {t : State} (ctl : Controls s c) (see : Int)
    (same : Same (W Register.SEE see s) t) : Controls t c :=
  (ctl.see see).same same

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
  ⟨scope ctl cfg walk op tc D, rfl, ctl.memory, width, quantity, ctl.littleRun, ctl.ready,
    ctl.frame⟩

/-- A crossing pair access. -/
theorem cross (ctl : Controls s c) (cfg : cfgAt s va = some c) (walk : WalkPresent s c va)
    (width : n = 8 ∨ n = 16) (aligned : isAligned va (n / 2) = true)
    (crosses : ¬ inQuantity16 va n) (op : MemOp) (tc : Bool) (D : AccessDescriptor) :
    Cross s va n (accGPR0 op false false tc D s.regs) c :=
  ⟨scope ctl cfg walk op tc D, rfl, ctl.memory, width, aligned, crosses, ctl.littleRun, ctl.ready,
    ctl.frame⟩

end IsaWitness.Release.Export.TwoRunCallProfile
end
