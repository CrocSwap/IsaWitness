/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Ptrue.FinishDefs
public import IsaWitness.Std.Forms.Sve.Length.Gate
public import IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Ptrue.Fields

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Ptrue
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false
open IsaWitness.Std.SveAccess

def width (x : Fields) : Nat := Sail.Int.toNatChecked (Int.shiftl 8 x.size.toNat)

def destination (x : Fields) : Fin 16 := ⟨x.pd.toNat, x.pd.isLt⟩

def body (bti : Bool) (x : Fields) : Prog :=
  withVL fun vl => gate bti (EodCases.eodW bti
    (checkSVE (finish (destination x) vl (width x) x.pattern)))

end IsaWitness.Std.Forms.Sve.Ptrue
end
