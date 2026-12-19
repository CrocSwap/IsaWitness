/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.LevelWrite
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Fault.LevelWrite
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL
    IsaWitness.Std.Kit.Closure.WKeep
open IsaWitness.Std.Regime
namespace IsaWitness.Std.Leak.AtEL
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

theorem keepElK (el : BitVec 2) (h : el ≠ EL0) (sec : Bool) (s : State) (v : BitVec 2) :
    elK el sec (W level v s) = ((elK el sec s).1, W level v (elK el sec s).2) := by
  have not0 : (el == EL0) = false := by simpa using h
  unfold elK
  simp only [not0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
  rw [show haveAArch32EL (W level v s).regs el = haveAArch32EL s.regs el from rfl,
    show haveAArch64 (W level v s).regs = haveAArch64 s.regs from rfl]
  split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))

theorem secure (s : State) (v : BitVec 2) :
    isSecureBelowEL3 (W level v s) = ((isSecureBelowEL3 s).1, W level v (isSecureBelowEL3 s).2) :=
      by
  unfold isSecureBelowEL3
  rw [show haveEL (W level v s).regs EL3 = haveEL s.regs EL3 from rfl,
      show haveEL (W level v s).regs EL2 = haveEL s.regs EL2 from rfl,
      show featureAt (W level v s).regs .FEAT_SEL2 = featureAt s.regs .FEAT_SEL2 from rfl,
      show haveAArch64 (W level v s).regs = haveAArch64 s.regs from rfl]
  split <;> first | rfl | (split <;> rfl)

theorem keepUsing (el : BitVec 2) (h : el ≠ EL0) :
    Keep (ELUsingAArch32 el) := by
  rw [Keep.iff]
  unfold WKeep
  intro v s
  rw [elUsing_run _ _ h, elUsing_run _ _ h]
  unfold elUsing
  rw [secure]
  dsimp only
  rw [show bumpState 488 (bumpState 487 (W level v (isSecureBelowEL3 s).2)) =
      W level v (bumpState 488 (bumpState 487 (isSecureBelowEL3 s).2)) from rfl, keepElK _ h]
  rfl

end IsaWitness.Std.Leak.AtEL
