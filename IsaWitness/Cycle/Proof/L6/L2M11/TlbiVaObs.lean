/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L2M11.TlbiObs
public import IsaWitness.Cycle.Proof.L6.L2.TlbiDecode

@[expose] public noncomputable section

/-! # L6 Lane L2 M11 (`SysCache`): `TlbiVaObs` — `TLBI VA` oracle-draw independence (D1149) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Tlb

namespace IsaWitness.Cycle.Proof.L6.L2M11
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

/-- `tlbiObs` of `vaRec` is completely independent of the three oracle-drawn fields. -/
theorem vaRec_obs_indep (ip ip' ea ea' tg tg' sec reg vmid lv attr xt) (sh : Shareability) :
    tlbiObs { rec' := vaRec ip ea tg sec reg vmid lv attr xt, shareability := sh } =
      tlbiObs { rec' := vaRec ip' ea' tg' sec reg vmid lv attr xt, shareability := sh } := by
  simp only [tlbiObs, vaRec, tlbiDrawn, keepIf]
  simp [List.mem_cons]

/-- `TLBI VAA` observation also drops `asid`, `ipaspace`, `end_address_name`, and `tg`. -/
theorem vaa_obs_drawn_asid (i : TLBIInfo)
    (hop : i.rec'.op = .TLBIOp_VAA) (h64 : i.rec'.from_aarch64 = true) :
    (tlbiObs i).asid = none ∧ (tlbiObs i).ipaspace = none ∧
    (tlbiObs i).end_address_name = none ∧ (tlbiObs i).tg = none := by
  simp [tlbiObs, hop, h64, tlbiDrawn, keepIf]

/-- `TLBI VMALL` observation drops `asid`, `address`, `ipaspace`, `end_address_name`, `tg`. -/
theorem vmall_obs_drawn (i : TLBIInfo)
    (hop : i.rec'.op = .TLBIOp_VMALL) (h64 : i.rec'.from_aarch64 = true) :
    (tlbiObs i).asid = none ∧ (tlbiObs i).address = none ∧ (tlbiObs i).ipaspace = none := by
  simp [tlbiObs, hop, h64, tlbiDrawn, keepIf]

end IsaWitness.Cycle.Proof.L6.L2M11
