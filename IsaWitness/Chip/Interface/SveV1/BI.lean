/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.SveV1.LV2
public import IsaWitness.Chip.Interface.SveV1.MTransfer

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
open UserView Exception.SvcDecode
set_option autoImplicit false

/-- Immediate-addressed byte transfers for the four-form libc release. -/
structure LoadFactsBI (trace : VATrace) : Prop where
  retired : ∀ (real : Type) [SailReal real] {s t : State} {w : BitVec 32},
    TransferStart (loadKey true) s w → (__TopLevel (real := real) () : SailM Unit) s = .ok () t →
    t.regs.PSTATE.EL = EL0 →
    let p := planOf s w false true
    cycleA64Word s = some w ∧ Observed trace s t p false p.lanes ∧
      ∀ i < p.vlBits / 8, i ∉ p.lanes →
        ((projRegsSve t).zfull (w.extractLsb' 0 5).toFin).extractLsb' (8 * i) 8 = 0#8
  failed : ∀ (real : Type) [SailReal real] {s t : State} {w : BitVec 32},
    TransferStart (loadKey true) s w → (__TopLevel (real := real) () : SailM Unit) s = .ok () t →
    t.regs.PSTATE.EL ≠ EL0 → LoadFacts.entryZ s t

structure StoreFactsBI (trace : VATrace) : Prop where
  retired : ∀ (real : Type) [SailReal real] {s t : State} {w : BitVec 32},
    TransferStart (storeKey true) s w → (__TopLevel (real := real) () : SailM Unit) s = .ok () t →
    t.regs.PSTATE.EL = EL0 →
    let p := planOf s w true true
    cycleA64Word s = some w ∧ Observed trace s t p true p.lanes ∧
      (Leak.DescDisjoint s → Leak.El0PAInjOn s (fun a => a ∈ p.lanes.map p.va) →
        ∀ i ∈ p.lanes, ∀ pa, Leak.el0WritePA? s (p.va i) = some pa →
          t.mem.get? pa = some (sourceByte s w p i))
  prefixTaken : ∀ (real : Type) [SailReal real] {s t : State} {w : BitVec 32},
    TransferStart (storeKey true) s w → (__TopLevel (real := real) () : SailM Unit) s = .ok () t →
    t.regs.PSTATE.EL ≠ EL0 →
    let p := planOf s w true true
    ∃ n ≤ p.lanes.length, Observed trace s t p true (p.lanes.take n)

structure LoadTraceFactsBI (trace : VATrace) : Prop where
  failed : ∀ (real : Type) [SailReal real] {s t : State} {w : BitVec 32},
    TransferStart (loadKey true) s w → (__TopLevel (real := real) () : SailM Unit) s = .ok () t →
    t.regs.PSTATE.EL ≠ EL0 → TransferFault trace s t (planOf s w false true) false

/-- Companion to StoreFacts.prefixTaken. A fault excludes its pending store. -/
structure StoreTraceFactsBI (trace : VATrace) : Prop where
  failed : ∀ (real : Type) [SailReal real] {s t : State} {w : BitVec 32},
    TransferStart (storeKey true) s w → (__TopLevel (real := real) () : SailM Unit) s = .ok () t →
    t.regs.PSTATE.EL ≠ EL0 → TransferFault trace s t (planOf s w true true) true

end IsaWitness.Std.SveV1
