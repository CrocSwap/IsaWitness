/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.SveV1.BI
public import IsaWitness.Cycle.Interface.UserEntry
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.SveV1
open IsaWitness.Std.Release IsaWitness.Std.Exception.SvcDecode
namespace IsaWitness.Release.Observed.Sve
set_option autoImplicit false
@[expose] public noncomputable section

/-- At VL=128 the whole active-length destination may differ, including
inactive elements. The upper storage follows the retained entry rule.
LD1B BI/BR use integer address operands, so Zt cannot be an address alias. -/
def banks (zt : Fin 32) (a b : Fin 32 → BitVec 2048) : Prop :=
  ∀ j, (j ≠ zt → (b j).extractLsb' 0 128 = (a j).extractLsb' 0 128) ∧
    ((b j).extractLsb' 128 1920 = (a j).extractLsb' 128 1920 ∨
      (b j).extractLsb' 128 1920 = 0)

def dataEntry (s t : State) (w : BitVec 32) : Prop :=
  cycleA64Word s = some w ∧
    (let ec := ((Boundary.entryEsr t).toNat >>> 26) % 64
     ec = 0x24 ∨ ec = 0x34)

def entryZ (s t : State) (w : BitVec 32) : Prop :=
  LoadFacts.entryZ s t ∨
    (dataEntry s t w ∧ banks (w.extractLsb' 0 5).toFin (fun i => s.regs._Z[i])
      (fun i => t.regs._Z[i]))

def failed (imm : Bool) : Prop :=
  ∀ (real : Type) [SailReal real] {s t : State} {w : BitVec 32},
    TransferStart (loadKey imm) s w → (__TopLevel (real := real) () : SailM Unit) s = .ok () t →
    t.regs.PSTATE.EL ≠ EL0 → entryZ s t w

def effects (trace : VATrace) (s t : State) (w : BitVec 32) : Prop :=
  let p := planOf s w false true
  (t.regs.PSTATE.EL = EL0 ∧ Observed trace s t p false p.lanes ∧
    ∀ i < p.vlBits / 8, i ∉ p.lanes →
      ((UserView.projRegsSve t).zfull (w.extractLsb' 0 5).toFin).extractLsb' (8 * i) 8 = 0#8) ∨
  TransferFault trace s t p false ∧ t.regs.PSTATE.EL ≠ EL0 ∧ entryZ s t w

end
end IsaWitness.Release.Observed.Sve
