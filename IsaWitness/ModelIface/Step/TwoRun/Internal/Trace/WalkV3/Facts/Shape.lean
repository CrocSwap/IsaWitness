/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- Exact five event shapes emitted by `AArch64_TranslateAddress` under release walk controls:
a 4-byte GIC MMIO read at `GIC_BASE`, a TTW read, a TTW write, `translationStart`, or
`translationEnd`. -/
def WalkEventShape (e : Event) : Prop :=
  (∃ pa va ak tag, pa >>> 16 = GIC_BASE.toNat ∧ e = .memRead pa 4 va ak tag) ∨
  (∃ pa n va tag, e = .memRead pa n va (.AK_ttw ()) tag) ∨
  (∃ pa n va val tag, e = .memWrite pa n va (.AK_ttw ()) val tag) ∨
  (∃ tsi, e = .translationStart tsi) ∨
  (∃ ad, e = .translationEnd ad)

/-- Closure condition for an arbitrary event predicate `P : Event → Prop` to hold on every event
emitted by `AArch64_TranslateAddress` under release walk controls. -/
structure WalkEventPred (P : Event → Prop) : Prop where
  gicRead4 : ∀ pa va ak tag, pa >>> 16 = GIC_BASE.toNat → P (.memRead pa 4 va ak tag)
  ttwRead : ∀ pa n va tag, P (.memRead pa n va (.AK_ttw ()) tag)
  ttwWrite : ∀ pa n va val tag, P (.memWrite pa n va (.AK_ttw ()) val tag)
  translationStart : ∀ tsi, P (.translationStart tsi)
  translationEnd : ∀ ad, P (.translationEnd ad)

end IsaWitness.Std.Leak
