/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model
open Translate
set_option autoImplicit false

/-- One completed data byte. Its translation may also have updated a leaf descriptor. -/
structure ByteAccess where
  va : BitVec 64
  pa : Nat
  byte : BitVec 8
  store : Bool
  stream : Bool
  tag : Bool
  ntRead : Bool := false

def ByteAccess.kind (a : ByteAccess) : Sail.ConcurrencyInterfaceV1.Access_kind ArmFull.arm_acc_type :=
  .AK_arch (if a.ntRead then .SAcc_NT_SVE a.stream else .SAcc_SVE a.stream)

def ByteAccess.event (a : ByteAccess) : Event :=
  if a.store then
    .memWrite a.pa 1 (some a.va.toNat) a.kind (some a.byte) a.tag
  else .memRead a.pa 1 (some a.va.toNat) a.kind a.tag

/-- A successful flat byte at its own pre-state. Faults and MMIO are outside this relation. -/
def ByteAccess.flat (a : ByteAccess) (s t : State) : Prop :=
  isMMIO a.pa = false ∧
  if a.store then
    ∃ u, el0Write? s a.va = some (a.pa, u) ∧ t.mem.get? a.pa = some a.byte
  else el0ReadPA? s a.va = some a.pa ∧ el0ReadByte? s a.va = some a.byte

/-- Trace argument is instantiated with the real V3 classifier inside ModelIface.Step. -/
structure TraceFacts (trace : List Event → List (Option Nat × Nat × Bool)) : Prop where
  bytes : ∀ xs : List ByteAccess,
    trace (xs.map ByteAccess.event) = xs.map (fun a => (some a.va.toNat, 1, a.store))
  append : ∀ xs ys, trace (xs ++ ys) = trace xs ++ trace ys

end IsaWitness.Std.SveV1
