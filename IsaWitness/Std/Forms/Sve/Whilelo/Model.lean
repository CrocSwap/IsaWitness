/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Forms.Sve.Whilelo.Body

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Whilelo
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

noncomputable def modelCommit {n : Nat} (pd : Fin 16) (p w : Nat)
    (result : BitVec n) : SailM Unit := do
  let mask : BitVec n := Sail.BitVec.castWidth (Ones (n := p))
  let nzcv ← PredTest mask result w
  let a ← readReg Register.PSTATE
  writeReg Register.PSTATE { a with N := Sail.BitVec.extractLsb nzcv 3 3 }
  let b ← readReg Register.PSTATE
  writeReg Register.PSTATE { b with Z := Sail.BitVec.extractLsb nzcv 2 2 }
  let c ← readReg Register.PSTATE
  writeReg Register.PSTATE { c with C := Sail.BitVec.extractLsb nzcv 1 1 }
  let d ← readReg Register.PSTATE
  writeReg Register.PSTATE { d with V := Sail.BitVec.extractLsb nzcv 0 0 }
  P_set pd.val p (Sail.BitVec.castWidth result)

noncomputable def modelTail {r : Nat} (pd : Fin 16) (p n lanes w : Nat)
    (lhs rhs : BitVec r) : SailM Unit := do
  let init ← ((Sail.BitVec.castWidth) <$> (undefined_bitvector_at (← occLabel 5232)
    n) : SailM (BitVec n))
  let size := Sail.Int.toNatChecked (Int.ediv w 8)
  let (_, _, result) ← modelLoop lanes size lhs rhs init
  modelCommit pd p w result

noncomputable def modelFinish (pd : Fin 16) (vl w r : Nat) (rn rm : BitVec 5) : SailM Unit := do
  let p := Sail.Int.toNatChecked (Int.ediv vl 8)
  let lanes := Sail.Int.toNatChecked (Int.ediv vl w)
  let lhs ← ((Sail.BitVec.castWidth) <$> X_read rn.toNat r : SailM (BitVec r))
  let rhs ← ((Sail.BitVec.castWidth) <$> X_read rm.toNat r : SailM (BitVec r))
  modelTail pd p (Sail.Int.toNatChecked p) lanes w lhs rhs

end IsaWitness.Std.Forms.Sve.Whilelo
end
