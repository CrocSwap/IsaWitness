/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.EdscrHdeCore.Defs
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.Translate.Defs

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Leak IsaWitness.Std.Translate
set_option autoImplicit false

/-- Bundled `TScope`-scoped single-run congruence + scope preservation. -/
structure EHK {α : Type} (m : SailM α) : Prop where
  indep : EdscrHdeIndepOn TScope m
  ks : KeepsScope TScope m

/-- `WalkLeakDeterminedWeak` over `WalkRegsEqHDE` (add-only HDE+STATUS-only `_EDSCR` variant). -/
def WalkLeakDeterminedWeakHDE (Release : State → Prop) : Prop :=
  ∀ {s1 s2 t1 t2 : State} {va : BitVec 64} {acc : AccessDescriptor} {aligned : Bool} {size : Int}
    {ad1 ad2 : AddressDescriptor},
    Release s1 → Release s2 → acc.el = EL0 →
    WalkRegsEqHDE s1.regs s2.regs → s1.choiceState = s2.choiceState →
    s1.choiceOcc = s2.choiceOcc →
    AArch64_TranslateAddress va acc aligned size s1 = .ok ad1 t1 →
    AArch64_TranslateAddress va acc aligned size s2 = .ok ad2 t2 →
    (∀ a ∈ (eventDelta s1 t1).flatMap readBytes, memOf s1 a = memOf s2 a) →
      ad1 = ad2 ∧ (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
        WalkRegsEqHDE t1.regs t2.regs ∧ t1.choiceState = t2.choiceState ∧
        t1.choiceOcc = t2.choiceOcc ∧ (∀ pa, memOf s1 pa = memOf s2 pa → memOf t1 pa = memOf t2 pa)

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
