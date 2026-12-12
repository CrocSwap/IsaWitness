/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Write.Frame
public import IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Kit.SimdLengthQuery

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Write
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength

def storeP {n : Nat} (i : Fin 16) (v : BitVec n) : Prog :=
  .choose 514 .bool fun zero =>
    .setRegs (fun _ r => updateP i (predicateValue r._P[i] v zero) r) [.p i]
      (fun _ r => updateP_frames i (predicateValue r._P[i] v zero) r) .done

def writeP {n : Nat} (i : Fin 16) (v : BitVec n) : Prog :=
  testRegs streaming (lengthSetup true (storeP i v)) (lengthSetup false (storeP i v))

end IsaWitness.Std.Forms.Sve.Write
end
