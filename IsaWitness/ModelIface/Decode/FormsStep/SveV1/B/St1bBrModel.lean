/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Model

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1.St1bBr
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

open Bytes

noncomputable def fetch (x : Fields) (vl : Nat) : SailM (BitVec 64 × BitVec 64 × BitVec vl) := do
  let ptr ← modelReadBase x.rn
  let v ← X_read x.rm.toNat 64
  let src ← ((Sail.BitVec.castWidth) <$> Z_read (zt x).val vl : SailM (BitVec vl))
  pure (ptr, v, src)

noncomputable def modelAccess {p vl : Nat} (x : Fields) (mask : BitVec p)
    (init : BitVec vl) (b off : BitVec 64) : SailM Unit := do
  let d ← CreateAccDescSVE .MemOp_STORE false true true
  let active ← AnyActiveElement mask (width x)
  let (ptr, v, src) ← modelBase x.rn active (b, off, init) (fetch x vl)
  modelStore mask src (width x) (lanes x vl) (address (ptr,v)) d

noncomputable def modelAfter {p : Nat} (x : Fields) (vl n : Nat) (mask : BitVec p)
    (b : BitVec 64) : SailM Unit := do
  let off ← undefined_bitvector_at (← occLabel 6551) 64
  let init ← ((Sail.BitVec.castWidth) <$> undefined_bitvector_at (← occLabel 6552) n :
    SailM (BitVec vl))
  modelAccess x mask init b off

noncomputable def modelFinish (x : Fields) (vl : Nat) : SailM Unit := do
  let p := Sail.Int.toNatChecked (Int.ediv vl 8)
  let b ← undefined_bitvector_at (← occLabel 6550) 64
  let mask ← ((Sail.BitVec.castWidth) <$> P_read (pg x).val p :
    SailM (BitVec (Sail.Int.toNatChecked p)))
  modelAfter x vl (Sail.Int.toNatChecked vl) mask b

end IsaWitness.Std.SveV1.St1bBr
