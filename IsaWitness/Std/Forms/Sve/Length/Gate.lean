/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.EodCases
public import IsaWitness.Std.Kit.SveAccess.Program
import all IsaWitness.Std.Model.SimdAccess

@[expose] public section
namespace IsaWitness.Std.Forms.Sve
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess
set_option autoImplicit false

def enabled (r : Regs) : Bool := featureAt r .FEAT_SVE || featureAt r .FEAT_SME

def undefinedBody : Prog := .raise (fun _ => .Error_Undefined ())

def gate (bti : Bool) (next : Prog) : Prog :=
  testRegs enabled next (EodCases.eodW bti undefinedBody)

noncomputable def gateModel (next : SailM Unit) : SailM Unit := do
  let unavailable ← (do
    if (← do let sve ← HaveSVE (); pure (!sve)) then
      let sme ← HaveSME ()
      pure (!sme)
    else pure false)
  if unavailable then
    __ArmCertEndOfDecode ()
    sailThrow (.Error_Undefined ())
  else next

end IsaWitness.Std.Forms.Sve
end
