/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Ld1bBr.Body
public import IsaWitness.Std.Forms.Sve.Bytes.Pair
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Fields

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Ld1bBr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Bytes
set_option autoImplicit false

noncomputable def modelAccess {p vl : Nat} (x : Fields) (lanes : Nat) (mask : BitVec p)
    (init : BitVec vl) (data : BitVec 8) (b off : BitVec 64) : SailM Unit := do
  let d ← CreateAccDescSVE .MemOp_LOAD false true true
  let active ← AnyActiveElement mask (8 : Nat)
  let (ptr, v) ← modelBase x.rn active (b, off) (do
    let ptr ← modelReadBase x.rn
    let v ← X_read x.rm.toNat 64
    pure (ptr, v))
  modelLoadPair mask (zt x) lanes (address (ptr, v)) d data init

noncomputable def modelAfter {p : Nat} (x : Fields) (vl n lanes : Nat) (mask : BitVec p)
    (b : BitVec 64) : SailM Unit := do
  let init ← ((Sail.BitVec.castWidth) <$> undefined_bitvector_at (← occLabel 5924) n :
    SailM (BitVec vl))
  let data ← ((Sail.BitVec.castWidth) <$> undefined_bitvector_at (← occLabel 5925)
    8 : SailM (BitVec 8))
  let off ← undefined_bitvector_at (← occLabel 5926) 64
  modelAccess x lanes mask init data b off

noncomputable def modelFinish (x : Fields) (vl : Nat) : SailM Unit := do
  let p := Sail.Int.toNatChecked (Int.ediv vl 8)
  let b ← undefined_bitvector_at (← occLabel 5923) 64
  let mask ← ((Sail.BitVec.castWidth) <$> P_read (pg x).val p :
    SailM (BitVec (Sail.Int.toNatChecked p)))
  modelAfter x vl (Sail.Int.toNatChecked vl) p mask b

end IsaWitness.Std.Forms.Sve.Ld1bBr
end
