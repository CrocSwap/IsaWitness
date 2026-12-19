/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.InScopeOwn
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedFetch
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.Release.Export.SveV1.Step

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun.InScopeOwn
open ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Release.TwoRun (FetchReady)
open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config)
open IsaWitness.Std.SveV1 (stepSupplier)
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] stepSupplier

export _root_.IsaWitness.Release.TwoRun.InScopeOwn
  (inScope_of_own)

theorem own : IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts ∧
    IsaWitness.ModelIface.Step.StepFacts ∧
    ∃ (s t : State) (va : BitVec 64) (acc : AccessDescriptor) (c : Cfg),
      InScope s va acc c ∧ cfgAt t va = cfgAt s va ∧ c.regime = .Regime_EL20 ∧
      Register.SCTLR_EL2.get t.regs = Register.SCTLR_EL2.get s.regs ∧ t.mem = s.mem ∧
      CycleExecReady t ∧ Debug.Off t ∧ featureAt t.regs .FEAT_RME = false ∧
      Mem.security0 t.regs = .SS_NonSecure := by
  obtain ⟨c, a, h, _⟩ := mappedFetch
  have hi : InScope st 0#64 a c := by cases h.tr <;> assumption
  have hc : config = c := Option.some.inj hi.cfg
  subst c
  exact ⟨inferInstance, stepSupplier, st, st, 0#64, a, config, hi, rfl, rfl, rfl, rfl,
    entry.1, off, pairedReady.rmeOff, rfl⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun.InScopeOwn
