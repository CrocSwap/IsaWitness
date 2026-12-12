/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.UserContentRegsEqV2
public import IsaWitness.Std.Base.Schema.Defs

namespace IsaWitness.Std.Leak
open Sail ArmFull
set_option autoImplicit false

/-- Structural public control with a public SP_EL0. Every register update must
preserve the stronger agreement, including updates in a user-content footprint.
As in V1, call safety is a separate obligation. -/
@[expose] public def PublicControlProgV2 : Prog → Prop
  | .done => True
  | .setRegs g _ _ k =>
      (∀ s1 s2, UserContentRegsEqV2 s1.regs s2.regs →
        UserContentRegsEqV2 (g s1 s1.regs) (g s2 s2.regs)) ∧ PublicControlProgV2 k
  | .bump _ k => PublicControlProgV2 k
  | .skip ks k =>
      (∀ r1 r2, UserContentRegsEqV2 r1 r2 → ks r1 = ks r2) ∧ PublicControlProgV2 k
  | .peek f k =>
      (∀ r1 r2, UserContentRegsEqV2 r1 r2 → f r1 = f r2) ∧ (∀ v, PublicControlProgV2 (k v))
  | .choose _ u k =>
      (∀ l s1 s2 v1 v2, s1.choiceState = s2.choiceState →
        u.run l s1 = .ok v1 s1 → u.run l s2 = .ok v2 s2 → v1 = v2) ∧
      (∀ v, PublicControlProgV2 (k v))
  | .test c t e =>
      (∀ s1 s2, UserContentRegsEqV2 s1.regs s2.regs → c s1 = c s2) ∧
      PublicControlProgV2 t ∧ PublicControlProgV2 e
  | .call _ _ => True
  | .raise _ => True
end IsaWitness.Std.Leak
