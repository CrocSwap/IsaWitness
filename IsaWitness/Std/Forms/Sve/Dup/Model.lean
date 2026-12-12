/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Dup.Body
import all IsaWitness.Std.Forms.Sve.Dup.Body

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Dup
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false

noncomputable def source (rn : BitVec 5) : SailM (BitVec 64) :=
  if rn.toNat == 31 then SP_read () else X_read rn.toNat 64

noncomputable def modelFill (vl w : Nat) (v : BitVec 64) (init : BitVec vl) : SailM (BitVec vl) := do
  let lanes := Sail.Int.toNatChecked (Int.ediv vl w)
  let mut acc := init
  for i in [0:lanes -i 1:1]i do
    acc ← Elem_set acc i w (element w v)
  pure acc

noncomputable def modelFinish (zd : Fin 32) (vl w : Nat) (rn : BitVec 5) : SailM Unit := do
  let _ ← undefined_bitvector_at (← occLabel 5406) 64
  let v ← source rn
  let init ← ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← occLabel 5407)
    (Sail.Int.toNatChecked vl)) : SailM (BitVec vl))
  let result ← modelFill vl w v init
  Z_set zd.val vl (Sail.BitVec.castWidth result)

end IsaWitness.Std.Forms.Sve.Dup
end
