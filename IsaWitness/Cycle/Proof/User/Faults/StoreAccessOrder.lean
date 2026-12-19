/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Faults.BranchTail
public import IsaWitness.Cycle.Proof.User.Lanes.StructureTargets
public import IsaWitness.Cycle.Proof.User.Faults.StructureStoreOrder
public import IsaWitness.ModelIface.Core.Interface.Vocab.Kit.LoadStore.SIMDStructureLane

@[expose] public noncomputable section

/-! # User Lane L5B (`M3`): `StoreAccessOrder` — `ErrorOrder` for SIMD structure store loops -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Lanes

namespace IsaWitness.Cycle.Proof.User.Faults
set_option autoImplicit false

theorem errorOrder_storeStructureLane (sz : StructureSize) (e : Nat) (rt : Fin 32)
    (addr : BitVec 64) (acc : AccessDescriptor) {k : Prog} (hk : ErrorOrder k) :
    ErrorOrder (storeStructureLane sz e rt addr acc k) := by
  unfold storeStructureLane
  exact fun _ => Or.inl ⟨fun _ => id, fun _ => hk⟩

theorem errorOrder_structureExitProg (rn : BitVec 5) (post : Option (BitVec 5))
    (base off : BitVec 64) : ErrorOrder (structureExitProg rn post base off) :=
  (BranchTail.structureExitProg rn post base off).errorOrder

theorem errorOrder_storeLaneLoop {α : Type}
    (sz : Nat → α → StructureSize) (elem : Nat → α → Nat) (reg : Nat → α → Fin 32)
    (addr : Nat → α → BitVec 64) (acc : AccessDescriptor) (step : Nat → α → α)
    (start n : Nat) (st : α) {k : α → Prog} (hk : ∀ a, ErrorOrder (k a)) :
    ErrorOrder (RangeTransfer.programFrom start n
      (fun i a rest => storeStructureLane (sz i a) (elem i a) (reg i a) (addr i a) acc
        (rest (step i a))) st k) :=
  errorOrder_rangeTransfer _
    (fun _ _ _ hk' => errorOrder_storeStructureLane _ _ _ _ acc (hk' _))
    start n st hk

theorem errorOrder_storeRegisters (sz : StructureSize) (e : Nat) (base : BitVec 64)
    (acc : AccessDescriptor) (start n : Nat) (st : BitVec 64 × Fin 32)
    {k : BitVec 64 × Fin 32 → Prog} (hk : ∀ a, ErrorOrder (k a)) :
    ErrorOrder (RangeTransfer.programFrom start n
      (fun _ p rest => storeStructureLane sz e p.2 (base + p.1) acc
        (rest (p.1 + BitVec.ofNat 64 sz.lane.bytes, rotateRegister p.2 1))) st k) :=
  errorOrder_storeLaneLoop (fun _ _ => sz) (fun _ _ => e) (fun _ p => p.2)
    (fun _ p => base + p.1) acc
    (fun _ p => (p.1 + BitVec.ofNat 64 sz.lane.bytes, rotateRegister p.2 1))
    start n st hk

theorem errorOrder_storeElements (sz : StructureSize) (count : Nat) (rt : Fin 32)
    (base : BitVec 64) (acc : AccessDescriptor) (start n : Nat) (off : BitVec 64)
    {k : BitVec 64 → Prog} (hk : ∀ a, ErrorOrder (k a)) :
    ErrorOrder (RangeTransfer.programFrom start n
      (fun e p rest => RangeTransfer.programFrom 0 count
        (fun _ c next => storeStructureLane sz e c.2 (base + c.1) acc
          (next (c.1 + BitVec.ofNat 64 sz.lane.bytes, rotateRegister c.2 1)))
        (p, rt) (fun c => rest c.1)) off k) :=
  errorOrder_rangeTransfer _
    (fun e p _ hk' => errorOrder_storeRegisters sz e base acc 0 count (p, rt) (fun c => hk' c.1))
    start n off hk

theorem errorOrder_storeBaseAndExit (sites : List Nat) (rn : BitVec 5) (tag : Bool)
    (post : Option (BitVec 5)) (stride : BitVec 64)
    {body : AccessDescriptor → BitVec 64 → Prog → Prog}
    (hbody : ∀ a b k, ErrorOrder k → ErrorOrder (body a b k)) :
    ErrorOrder (structureBaseProg sites false rn tag
      (fun acc base => body acc base (structureExitProg rn post base stride))) :=
  errorOrder_structureBaseProg sites false rn tag fun acc base =>
    hbody acc base _ (errorOrder_structureExitProg rn post base stride)

end IsaWitness.Cycle.Proof.User.Faults
