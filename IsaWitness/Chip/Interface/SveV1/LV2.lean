/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.SveV1.L

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
open UserView Exception.SvcDecode
set_option autoImplicit false

/-- At GB10 VL, exception entry can independently clear each register's uppers. -/
def LoadFacts.entryZ (s t : State) : Prop :=
  ∀ j : Fin 32,
    (t.regs._Z[j]).extractLsb' 0 128 = (s.regs._Z[j]).extractLsb' 0 128 ∧
    (t.regs._Z[j] = s.regs._Z[j] ∨
      t.regs._Z[j] = ((s.regs._Z[j]).extractLsb' 0 128).zeroExtend 2048)

/-- A failed LD1B commits no low lanes, even when exception entry clears uppers. -/
def LoadFacts.failedV2 : Prop :=
  ∀ (real : Type) [SailReal real] (imm : Bool) {s t : State} {w : BitVec 32},
    TransferStart (loadKey imm) s w → (__TopLevel (real := real) () : SailM Unit) s = .ok () t →
    t.regs.PSTATE.EL ≠ EL0 → entryZ s t

structure LoadFactsV2 (trace : VATrace) : Prop where
  retired : ∀ (real : Type) [SailReal real] (imm : Bool) {s t : State} {w : BitVec 32},
    TransferStart (loadKey imm) s w → (__TopLevel (real := real) () : SailM Unit) s = .ok () t →
    t.regs.PSTATE.EL = EL0 →
    let p := planOf s w false imm
    cycleA64Word s = some w ∧ Observed trace s t p false p.lanes ∧
      ∀ i < p.vlBits / 8, i ∉ p.lanes →
        ((projRegsSve t).zfull (w.extractLsb' 0 5).toFin).extractLsb' (8 * i) 8 = 0#8
  failed : LoadFacts.failedV2

end IsaWitness.Std.SveV1
