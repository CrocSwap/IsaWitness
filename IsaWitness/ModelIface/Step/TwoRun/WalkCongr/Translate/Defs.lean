/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.Core.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Pair.Scope
public import IsaWitness.ModelIface.Step.Exception.Internal.Frames.CacheWalkFaultLoop.Controls

@[expose] public noncomputable section
namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Leak IsaWitness.Std.Translate IsaWitness.Std.UserView.Decode.CacheWalk
set_option autoImplicit false

/-- Release scope for `AArch64_TranslateAddress` congruence. -/
def TScope (s : State) : Prop :=
  WalkOff s ∧ IsaWitness.Std.Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
    _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
    _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1

/-- Bundled `TScope`-scoped single-run congruence + scope preservation. -/
structure WK {α : Type} (m : SailM α) : Prop where
  sc : WalkCongrOn TScope m
  ks : KeepsScope TScope m

/-- Weakened `WalkLeakDetermined`: requires only `WalkRegsEq` instead of `UserContentRegsEq`. -/
def WalkLeakDeterminedWeak (Release : State → Prop) : Prop :=
  ∀ (s1 s2 : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int)
    (ad1 ad2 : AddressDescriptor) (t1 t2 : State),
    Release s1 → Register.__tlb_enabled.get s1.regs = false → featureAt s1.regs .FEAT_RME = false →
    acc.el = EL0 →
    WalkRegsEq s1.regs s2.regs → s1.choiceState = s2.choiceState →
    s1.choiceOcc = s2.choiceOcc →
    AArch64_TranslateAddress va acc aligned size s1 = .ok ad1 t1 →
    AArch64_TranslateAddress va acc aligned size s2 = .ok ad2 t2 →
    (∀ pa ∈ (eventDelta s1 t1).flatMap readBytes, memOf s1 pa = memOf s2 pa) →
      ad1 = ad2 ∧ (eventDelta s1 t1).map eraseValue = (eventDelta s2 t2).map eraseValue ∧
        WalkRegsEq t1.regs t2.regs ∧ t1.choiceState = t2.choiceState ∧
        t1.choiceOcc = t2.choiceOcc ∧
        ∀ pa, memOf s1 pa = memOf s2 pa → memOf t1 pa = memOf t2 pa

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
