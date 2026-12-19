/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Arch.Interface.Translate.Spec

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Cycle.Proof.User.Cache
set_option autoImplicit false

/-- Register-level predicate for a DC ZVA access descriptor at EL0 NonSecure non-transactional. -/
structure DcZeroDescProps (acc : AccessDescriptor) : Prop where
  acctype : acc.acctype = .AccessType_DCZero
  el0 : acc.el = EL0
  nonSecure : acc.ss = .SS_NonSecure
  nonTx : acc.transactional = false
  nonFault : acc.nonfault = false
  firstFault : acc.firstfault = false

end IsaWitness.Cycle.Proof.User.Cache
