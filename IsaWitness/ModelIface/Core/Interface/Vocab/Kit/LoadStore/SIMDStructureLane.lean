/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.SIMDStructureLane

@[expose] public noncomputable section

/-! Vocabulary moved from Core.P `Kit.LoadStore.SIMDStructureLane` with the same names (D821/D822/D825):
shared by Core.P and Step. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.UserView
open IsaWitness.Std.UserView
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit
def structureElemRead (sz : StructureSize) (e : Nat) (v : BitVec sz.bits) : BitVec sz.lane.bits :=
  Sail.BitVec.castWidth (Sail.BitVec.extractLsb v
    (Sail.Int.toNatChecked ((e : Int) * sz.lane.bits + sz.lane.bits - 1))
    (Sail.Int.toNatChecked ((e : Int) * sz.lane.bits)))
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit
def structureElemPut (sz : StructureSize) (e : Nat) (v : BitVec sz.bits) (lane : BitVec
    sz.lane.bits) :
    BitVec sz.bits :=
  Sail.BitVec.castWidth (Sail.BitVec.updateSubrange v
    (Sail.Int.toNatChecked (((e : Int) + 1) * sz.lane.bits - 1))
    (Sail.Int.toNatChecked ((e : Int) * sz.lane.bits)) (Sail.BitVec.castWidth lane))
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit
/-- An element load reads the current register before the access, and commits it before the next
  lane. -/
def loadStructureLane (sz : StructureSize) (e : Nat) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) (next : Prog) : Prog :=
  .peek (SimdReg.readV rt sz.bits) fun current =>
  .call (fun _ => .mem (.read addr sz.lane.bytes acc)) fun lane =>
    (SimdReg.writeV rt (fun _ => structureElemPut sz e current lane)).thenProg next
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.LdstKit
def storeStructureLane (sz : StructureSize) (e : Nat) (rt : Fin 32) (addr : BitVec 64)
    (acc : AccessDescriptor) (next : Prog) : Prog :=
  .peek (SimdReg.readV rt sz.bits) fun current =>
  .call (fun _ => .mem (.write addr sz.lane.bytes acc (structureElemRead sz e current))) fun _ =>
      next
end IsaWitness.Std.LdstKit
