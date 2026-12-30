/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.Atomic
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
set_option autoImplicit false

namespace IsaWitness.Std.Mem.Store.Atomic

def WritePath {n : Nat} (op : MemAtomicOp) (ad : AddressDescriptor)
    (acc : AccessDescriptor) (compare operand : BitVec (8*n)) (r : State)
    (old : BitVec (8*n)) (t : State) : Prop :=
  if (result op old compare operand).1 then t.events = r.events else
    ∃ u status, u.events = r.events ∧
      PhysMemWrite ad n { acc with acqsc := false } none
        (result op old compare operand).2 u = .ok status t


def PathAt (aligned : Bool) {n : Nat} (va : BitVec 64) (acc : AccessDescriptor)
    (cmp operand : BitVec (8*n)) (s : State) (old : BitVec (8*n)) (t : State) : Prop :=
  ∃ q u d r e ad request status,
    Frame s q ∧ AArch64_TranslateAddress va acc aligned request q = .ok ad u ∧
    IsFault ad = false ∧ d.events = u.events ∧
    PhysMemRead ad n { acc with relsc := false } none d = .ok (status, old) r ∧
    e.events = r.events ∧
    WritePath acc.modop ad acc cmp operand e old t

abbrev AccessPath {n : Nat} (va : BitVec 64) (acc : AccessDescriptor)
    (cmp operand : BitVec (8*n)) (s : State) (old : BitVec (8*n)) (t : State) : Prop :=
  PathAt true va acc cmp operand s old t


end IsaWitness.Std.Mem.Store.Atomic
