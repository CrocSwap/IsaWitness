/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.SveV1.M

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
open UserView Exception.SvcDecode
set_option autoImplicit false

def loadKey (immediate : Bool) : DeltaKey := if immediate then .ld1bBi else .ld1bBr

/-- Byte loads have unit stride. A fault before commit keeps the entire Z bank. -/
structure LoadFacts (trace : VATrace) : Prop where
  retired : ∀ (real : Type) [SailReal real] (imm : Bool) {s t : State} {w : BitVec 32},
    TransferStart (loadKey imm) s w → (__TopLevel (real := real) () : SailM Unit) s = .ok () t →
    t.regs.PSTATE.EL = EL0 →
    let p := planOf s w false imm
    cycleA64Word s = some w ∧ Observed trace s t p false p.lanes ∧
      ∀ i < p.vlBits / 8, i ∉ p.lanes →
        ((projRegsSve t).zfull (w.extractLsb' 0 5).toFin).extractLsb' (8 * i) 8 = 0#8
  failed : ∀ (real : Type) [SailReal real] (imm : Bool) {s t : State} {w : BitVec 32},
    TransferStart (loadKey imm) s w → (__TopLevel (real := real) () : SailM Unit) s = .ok () t →
    t.regs.PSTATE.EL ≠ EL0 → t.regs._Z = s.regs._Z

/- D1213: LoadFacts.failed is SUSPECT-FALSE. See SveV1.UpperWitness.changed on GB10.
Use LoadFacts.failedV2 for the exception-entry effect. -/

end IsaWitness.Std.SveV1
