/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.L6WalkV3.Address

/-!
# `WalkEventX`: walk events with no SME/DCZero/GCS write (Lane CO, O-StxrFail scoped route)

An instance of the CT lane's generic walk closure (`WalkEventPred`, `translateAddress_walkEventP`)
with `WalkEventX` = `WalkEventV3` and not an SME/DCZero/GCS write.
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Leak
set_option autoImplicit false

/-- An SME, DCZero or GCS valued write: explicit for the memory-model bridge (`armCls`) but not
for `isExplicitV3`. -/
def archExtraWrite : Event → Bool
  | .memWrite _ _ _ (.AK_arch (.SAcc_SME _)) (some _) _ => true
  | .memWrite _ _ _ (.AK_arch (.SAcc_DCZero _)) (some _) _ => true
  | .memWrite _ _ _ (.AK_arch (.SAcc_GCS _)) (some _) _ => true
  | _ => false

/-- `WalkEventV3` strengthened with "not an SME/DCZero/GCS write". -/
def WalkEventX (e : Event) : Prop := WalkEventV3 e ∧ archExtraWrite e = false

theorem walkEventPred_X : WalkEventPred WalkEventX :=
  ⟨fun pa va ak tag h => ⟨walkEventPred_V3.gicRead4 pa va ak tag h, rfl⟩,
   fun pa n va tag => ⟨walkEventPred_V3.ttwRead pa n va tag, rfl⟩,
   fun pa n va val tag => ⟨walkEventPred_V3.ttwWrite pa n va val tag, by cases val <;> rfl⟩,
   fun tsi => ⟨walkEventPred_V3.translationStart tsi, rfl⟩,
   fun ad => ⟨walkEventPred_V3.translationEnd ad, rfl⟩⟩

/-- Every event of an EL0 `AArch64_TranslateAddress` under the release walk controls satisfies
`WalkEventX`. -/
theorem translateAddress_walkEventX (va : BitVec 64) (acc : AccessDescriptor)
    (aligned : Bool) (size : Int) (el : acc.el = EL0)
    (s u : State) (ad : AddressDescriptor)
    (htlb : Register.__tlb_enabled.get s.regs = false)
    (hrme : featureAt s.regs .FEAT_RME = false)
    (hreg : IsaWitness.Std.Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20)
    (hmde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hhde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1)
    (hrun : AArch64_TranslateAddress va acc aligned size s = .ok ad u) :
    EventsPrefix s u ∧ ∀ e ∈ eventDelta s u, WalkEventX e :=
  translateAddress_walkEventP walkEventPred_X va acc aligned size el s u ad htlb hrme hreg hmde hhde
    hrun

end IsaWitness.Std.Leak
end
