/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Run

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Cycle.Proof.User.Maintenance
set_option autoImplicit false

/-- The `TLBIRecord` for `TLBI VA`, parameterized by its three oracle-drawn fields
(`ipaspace`, `end_address_name`, `tg`). -/
def vaRec (ip : PASpace) (ea : BitVec 64) (tg : BitVec 2) (sec : SecurityState)
    (reg : Regime) (vmid : BitVec 16) (lv : TLBILevel) (attr : TLBIMemAttr)
    (xt : BitVec 64) : TLBIRecord :=
  { op := .TLBIOp_VA, from_aarch64 := true, security := sec, regime := reg, vmid := vmid,
    asid := Sail.BitVec.extractLsb xt 63 48, level := lv, attr := attr, ipaspace := ip,
    address := Sail.BitVec.zeroExtend ((Sail.BitVec.extractLsb xt 43 0) +++ (Zeros (n := 12))) 64,
    end_address_name := ea, d64 := true,
    d128 := if (Sail.BitVec.castWidth (m := 2)
      (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb xt 47 44) 3 2) == (0b00#2 : BitVec 2))
      then true else false,
    ttl := Sail.BitVec.extractLsb xt 47 44, tg := tg }

end IsaWitness.Cycle.Proof.User.Maintenance
