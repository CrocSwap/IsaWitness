/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Model

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1.St1bBi
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

open Bytes

noncomputable def fetch (x : Fields) (vl : Nat) : SailM (BitVec 64 × BitVec vl) := do
  let ptr ← modelReadBase x.rn
  let src ← ((Sail.BitVec.castWidth) <$> Z_read (zt x).val vl : SailM (BitVec vl))
  pure (ptr, src)

noncomputable def modelAccess {p vl : Nat} (x : Fields) (mask : BitVec p)
    (init : BitVec vl) (b : BitVec 64) : SailM Unit := do
  let d ← CreateAccDescSVE .MemOp_STORE false true (x.rn.toNat != 31)
  let active ← AnyActiveElement mask (width x)
  let (ptr, src) ← modelBase x.rn active (b, init) (fetch x vl)
  modelStore mask src (width x) (lanes x vl) (address x.imm4.toInt (lanes x vl) ptr) d

noncomputable def modelAfter {p : Nat} (x : Fields) (vl n : Nat) (mask : BitVec p)
    (b : BitVec 64) : SailM Unit := do
  let init ← ((Sail.BitVec.castWidth) <$> undefined_bitvector_at (← occLabel 6699) n :
    SailM (BitVec vl))
  modelAccess x mask init b

noncomputable def modelFinish (x : Fields) (vl : Nat) : SailM Unit := do
  let p := Sail.Int.toNatChecked (Int.ediv vl 8)
  let b ← undefined_bitvector_at (← occLabel 6698) 64
  let mask ← ((Sail.BitVec.castWidth) <$> P_read (pg x).val p :
    SailM (BitVec (Sail.Int.toNatChecked p)))
  modelAfter x vl (Sail.Int.toNatChecked vl) mask b

end IsaWitness.Std.SveV1.St1bBi
