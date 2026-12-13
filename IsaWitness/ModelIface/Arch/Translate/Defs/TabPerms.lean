module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.Frames

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.TabPerms` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.TabPerms`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

set_option maxRecDepth 100000

/-- What `AArch64_S1ApplyTablePerms` does to the hierarchical controls (EL1&0 / EL2&0, 64-bit
  descriptors). -/
def tpRel (p : Permissions) (d : BitVec 64) (p' : Permissions) : Prop :=
  p'.ap_table = (p.ap_table ||| Sail.BitVec.extractLsb d 62 61) ∧
  p'.uxn_table = (p.uxn_table ||| BitVec.setWidth 1 (BitVec.join1 [BitVec.access d 60])) ∧
  p'.pxn_table = (p.pxn_table ||| BitVec.setWidth 1 (BitVec.join1 [BitVec.access d 59]))

/-- The model's accumulated hierarchical controls agree with the spec's. -/
def permRel (p : Permissions) (t : TablePerms) : Prop :=
  p.ap_table.toNat = t.apTable ∧ (p.uxn_table == 1#1) = t.uxnTable ∧ (p.pxn_table == 1#1) =
      t.pxnTable

end IsaWitness.Std.Translate.Proof
