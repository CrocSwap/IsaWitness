/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.UserView.Interface.Abi
public import IsaWitness.Release.Export.TwoRunInterruptRam
public import IsaWitness.Release.Export.TwoRunInterruptStores
public import IsaWitness.ModelIface.Step.Export.RetWriteKeep

/-! The state between the two halves of a crossing pair. After the low half the high half is
again in scope, ready, configured and backed, so the crossing nodes get their premises from facts
at the state before the call. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Interrupt
open IsaWitness.Std (State)
open IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.Std.Cycle (BackedRam)
open IsaWitness.Std.UserView (CycleExecReady)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
open IsaWitness.Std.UserView.Abi (VA)
set_option autoImplicit false
set_option maxRecDepth 20000

variable {P : VA → Prop} {s t : State} {v w : VA} {c : Cfg} {acc : ArmFull.AccessDescriptor}
  {n al : Nat}

/-- A byte store removes no byte. -/
theorem storeBytes_isSome {n : Nat} (m : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat)
    (x : BitVec (8 * n)) {a : Nat} (h : (m.get? a).isSome = true) :
    ((storeBytes m pa x).get? a).isSome = true := by
  unfold storeBytes
  generalize (List.ofFn fun i : Fin n => (pa + i.val, x.extractLsb' (8 * i.val) 8)) = l
  induction l generalizing m with
  | nil => exact h
  | cons p l ih =>
    apply ih
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
    split
    · rfl
    · rw [← Std.ExtHashMap.get?_eq_getElem?]; exact h

theorem readyOfRegs (regs : t.regs = s.regs) (h : CycleExecReady s) : CycleExecReady t :=
  ⟨IsaWitness.Export.RetWriteKeep.stepReady_same_regs regs h.1, by rw [regs]; exact h.2⟩

end IsaWitness.Release.Export.Interrupt
end
