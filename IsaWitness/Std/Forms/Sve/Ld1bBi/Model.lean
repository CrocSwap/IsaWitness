/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Ld1bBi.Body
public import IsaWitness.Std.Forms.Sve.Bytes.Pair
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Fields

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Ld1bBi
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Bytes
set_option autoImplicit false

noncomputable def modelAccess {p vl : Nat} (x : Fields) (lanes : Nat) (mask : BitVec p)
    (init : BitVec vl) (data : BitVec 8) (b : BitVec 64) : SailM Unit := do
  let d ← CreateAccDescSVE .MemOp_LOAD false true (x.rn.toNat != 31)
  let active ← AnyActiveElement mask (8 : Nat)
  let ptr ← modelBase x.rn active b (modelReadBase x.rn)
  modelLoadPair mask (zt x) lanes (address x.imm4.toInt lanes ptr) d data init

noncomputable def modelAfter {p : Nat} (x : Fields) (vl n lanes : Nat) (mask : BitVec p)
    (b : BitVec 64) : SailM Unit := do
  let init ← ((Sail.BitVec.castWidth) <$> undefined_bitvector_at (← occLabel 6141) n :
    SailM (BitVec vl))
  let data ← ((Sail.BitVec.castWidth) <$> undefined_bitvector_at (← occLabel 6142)
    8 : SailM (BitVec 8))
  modelAccess x lanes mask init data b

noncomputable def modelFinish (x : Fields) (vl : Nat) : SailM Unit := do
  let p := Sail.Int.toNatChecked (Int.ediv vl 8)
  let b ← undefined_bitvector_at (← occLabel 6140) 64
  let mask ← ((Sail.BitVec.castWidth) <$> P_read (pg x).val p :
    SailM (BitVec (Sail.Int.toNatChecked p)))
  modelAfter x vl (Sail.Int.toNatChecked vl) p mask b

end IsaWitness.Std.Forms.Sve.Ld1bBi
end
