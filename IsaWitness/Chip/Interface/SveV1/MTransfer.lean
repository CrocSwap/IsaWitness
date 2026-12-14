/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.SveV1.MExit
public import IsaWitness.Chip.Interface.SveV1.L
public import IsaWitness.Chip.Interface.SveV1.S

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- Companion to LoadFacts.failed. An uncommitted Z register does not by itself
determine how many data bytes were observed before the exception. -/
structure LoadTraceFacts (trace : VATrace) : Prop where
  failed : ∀ (real : Type) [SailReal real] (imm : Bool) {s t : State} {w : BitVec 32},
    TransferStart (loadKey imm) s w → (__TopLevel (real := real) () : SailM Unit) s = .ok () t →
    t.regs.PSTATE.EL ≠ EL0 → TransferFault trace s t (planOf s w false imm) false

/-- Companion to StoreFacts.prefixTaken. A fault excludes its pending store. -/
structure StoreTraceFacts (trace : VATrace) : Prop where
  failed : ∀ (real : Type) [SailReal real] (imm : Bool) {s t : State} {w : BitVec 32},
    TransferStart (storeKey imm) s w → (__TopLevel (real := real) () : SailM Unit) s = .ok () t →
    t.regs.PSTATE.EL ≠ EL0 → TransferFault trace s t (planOf s w true imm) true

end IsaWitness.Std.SveV1
