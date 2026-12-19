/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.Arch.Interface.Translate.Equiv

@[expose] public noncomputable section

namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Translate
set_option autoImplicit false

/-- A pair of successful EL0 translations under the release controls, with TLB modelling
and RME off. Agreement on the descriptor bytes actually read in the first run suffices.
The result preserves public registers, oracle state and previously equal memory bytes. -/
def WalkLeakDetermined (Release : State → Prop) : Prop :=
  ∀ (s1 s2 : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
    (ad1 ad2 : AddressDescriptor) (t1 t2 : State),
    Release s1 → Register.__tlb_enabled.get s1.regs = false → featureAt s1.regs .FEAT_RME = false →
    acc.el = EL0 →
    UserContentRegsEq s1.regs s2.regs → s1.choiceState = s2.choiceState →
    s1.choiceOcc = s2.choiceOcc →
    AArch64_TranslateAddress va acc aligned size s1 = .ok ad1 t1 →
    AArch64_TranslateAddress va acc aligned size s2 = .ok ad2 t2 →
    (∀ pa ∈ (eventDelta s1 t1).flatMap readBytes, memOf s1 pa = memOf s2 pa) →
      ad1 = ad2 ∧ (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
        UserContentRegsEq t1.regs t2.regs ∧ t1.choiceState = t2.choiceState ∧
        t1.choiceOcc = t2.choiceOcc ∧
        ∀ pa, memOf s1 pa = memOf s2 pa → memOf t1 pa = memOf t2 pa

end IsaWitness.Std.Leak
