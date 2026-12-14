/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.SveV1.M

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
open UserView Exception.SvcDecode
set_option autoImplicit false

def storeKey (immediate : Bool) : DeltaKey := if immediate then .st1bBi else .st1bBr

def sourceByte (s : State) (w : BitVec 32) (p : BytePlan) (i : Nat) : BitVec 8 :=
  ((projRegsSve s).zfull (w.extractLsb' 0 5).toFin).extractLsb' (8 * p.stride * i) 8

/-- Address translation and absence of aliases are explicit in the readback endpoint. -/
structure StoreFacts (trace : VATrace) : Prop where
  retired : ∀ (real : Type) [SailReal real] (imm : Bool) {s t : State} {w : BitVec 32},
    TransferStart (storeKey imm) s w → (__TopLevel (real := real) () : SailM Unit) s = .ok () t →
    t.regs.PSTATE.EL = EL0 →
    let p := planOf s w true imm
    cycleA64Word s = some w ∧ Observed trace s t p true p.lanes ∧
      (Leak.DescDisjoint s → Leak.El0PAInjOn s (fun a => a ∈ p.lanes.map p.va) →
        ∀ i ∈ p.lanes, ∀ pa, Leak.el0WritePA? s (p.va i) = some pa →
          t.mem.get? pa = some (sourceByte s w p i))
  prefixTaken : ∀ (real : Type) [SailReal real] (imm : Bool) {s t : State} {w : BitVec 32},
    TransferStart (storeKey imm) s w → (__TopLevel (real := real) () : SailM Unit) s = .ok () t →
    t.regs.PSTATE.EL ≠ EL0 →
    let p := planOf s w true imm
    ∃ n ≤ p.lanes.length, Observed trace s t p true (p.lanes.take n)

end IsaWitness.Std.SveV1
