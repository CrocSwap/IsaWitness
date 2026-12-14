/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.SveV1.BFields

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1.Bytes
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

noncomputable def modelStoreStep {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (i : Int) (_ : Unit) : SailM Unit := do
  if ← ActivePredicateElement mask i w then
    let elem ← ((Sail.BitVec.castWidth) <$> Elem_read src i w : SailM (BitVec w))
    Mem_set (addr i) 1 acc (Sail.BitVec.castWidth (Sail.BitVec.extractLsb elem
      (Sail.Int.toNatChecked ((8 : Nat) -i 1)) 0))
  else pure ()

noncomputable def modelStore {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) : SailM Unit := do
  let mut v := ()
  for i in [0:lanes -i 1:1]i do
    v ← modelStoreStep mask src w addr acc i v
  pure v

noncomputable def modelLoadStep {p vl : Nat} (mask : BitVec p)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (i : Int)
    (b : BitVec 8 × BitVec vl) : SailM (BitVec 8 × BitVec vl) := do
  let (data, result) := b
  if ← ActivePredicateElement mask i 8 then
    let v ← ((Sail.BitVec.castWidth) <$> Mem_read (addr i) 1 acc : SailM (BitVec 8))
    let data : BitVec 8 := Sail.BitVec.castWidth v
    let w ← ((Sail.BitVec.castWidth) <$> Extend data 8 true : SailM (BitVec 8))
    let out ← Elem_set result i 8 (Sail.BitVec.castWidth w)
    pure (data, out)
  else
    let out ← Elem_set result i 8 (Sail.BitVec.castWidth (Zeros (n := 8)))
    pure (data, out)

noncomputable def modelLoad {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec vl) :
    SailM Unit := do
  let mut b := (data, result)
  for i in [0:lanes -i 1:1]i do
    b ← modelLoadStep mask addr acc i b
  Z_set zt.val vl (Sail.BitVec.castWidth b.2)

noncomputable def modelBase {α : Type} (rn : BitVec 5) (active : Bool) (idle : α)
    (fetch : SailM α) :
    SailM α := do
  if !active then
    let check ← if rn.toNat == 31 then
        ConstrainUnpredictableBool .Unpredictable_CHECKSPNONEACTIVE
      else pure false
    if check then CheckSPAlignment () else pure ()
    pure idle
  else
    if rn.toNat == 31 then CheckSPAlignment () else pure ()
    fetch

noncomputable def modelReadBase (rn : BitVec 5) : SailM (BitVec 64) :=
  if rn.toNat == 31 then SP_read () else X_read rn.toNat 64

end IsaWitness.Std.SveV1.Bytes
