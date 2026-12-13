module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Translate.Internal.L4Stmt

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.L4.OP` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.L4.OP`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate

-- CORE: isolate the three-bit AP update from the descriptor and from permission queries.
omit hMF in
def outputPermAt (dbm : Bool) (p : Permissions) (d : BitVec 64) : Permissions :=
  let direct := { p with
    ap := Sail.BitVec.updateSubrange p.ap 2 1 (Sail.BitVec.extractLsb d 7 6)
    uxn := BitVec.ofBool (d.getLsbD 54)
    pxn := BitVec.ofBool (d.getLsbD 53) }
  if dbm then
    { direct with ap := BitVec.update direct.ap 2 (Bit 0#1) }
  else direct

omit hMF in
def outputPermFields (expected actual : Permissions) : Prop :=
  actual.ap = expected.ap ∧ actual.uxn = expected.uxn ∧ actual.pxn = expected.pxn ∧
  actual.ap_table = expected.ap_table ∧ actual.uxn_table = expected.uxn_table ∧
    actual.pxn_table = expected.pxn_table

omit hMF in
/-- The leaf AP and execute controls are taken from the descriptor. Hardware dirty
management clears AP[2]. The accumulated table permissions carry through. -/
def opRel (c : Cfg) (p : Permissions) (d : BitVec 64) (q : Permissions) : Prop :=
  outputPermFields (outputPermAt (c.dbmWritable d.toNat) p d) q

-- CORE: the trailing overlay logic may change po_index. The direct and table
-- controls are the same on both overlay branches and retain the exact DBM update.
end IsaWitness.Std.Translate.Proof
