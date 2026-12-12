/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.LoadStore.Align.Defs
public import IsaWitness.Std.Forms.Sve.Mask.Active

@[expose] public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

open LdstKit

/-- With an empty mask, SP alignment is checked only when the model's
CHECKSPNONEACTIVE draw requests it. No base register is then read for data. -/
def selectBase (rn : BitVec 5) (active : Bool) (idle fetch : Prog) : Prog :=
  if !active then
    if rn.toNat == 31 then
      .choose 514 .bool fun check => if check then spCheckProg idle else idle
    else idle
  else if rn.toNat == 31 then spCheckProg fetch else fetch

noncomputable def modelBase {α : Type} (rn : BitVec 5) (active : Bool) (idle : α) (fetch : SailM α) :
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

def base (rn : BitVec 5) (r : Regs) : BitVec 64 :=
  if rn.toNat == 31 then r.SP_EL0 else (r.gpr[rn.toNat]?).getD 0

noncomputable def modelReadBase (rn : BitVec 5) : SailM (BitVec 64) :=
  if rn.toNat == 31 then SP_read () else X_read rn.toNat 64

end IsaWitness.Std.Forms.Sve.Bytes
end
