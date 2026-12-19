/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.Features

@[expose] public section

/-! # User Lane L2 M11 (`SysCache`): `TlbiObs` — TLBI observation projection (D1149) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Cycle.Proof.User.Maintenance
set_option autoImplicit false

/-- The `TLBIRecord` fields an operation may leave oracle-drawn. -/
inductive TlbiField where
  | from_aarch64 | security | regime | vmid | asid | ipaspace
  | address | end_address_name | d64 | d128 | ttl | tg
  deriving DecidableEq, Repr

/-- The fields the model leaves oracle-drawn for a TLBI operation, by `from_aarch64`. -/
def tlbiDrawn : TLBIOp → Bool → List TlbiField
  | .TLBIOp_ALL, false =>
      [.vmid, .asid, .ipaspace, .address, .end_address_name, .d64, .d128, .ttl, .tg]
  | .TLBIOp_ALL, true =>
      [.vmid, .asid, .ipaspace, .address, .end_address_name, .d64, .d128, .ttl, .tg]
  | .TLBIOp_ASID, false =>
      [.ipaspace, .address, .end_address_name, .d64, .d128, .ttl, .tg]
  | .TLBIOp_ASID, true =>
      [.ipaspace, .address, .end_address_name, .d64, .d128, .ttl, .tg]
  | .TLBIOp_DALL, false =>
      [.vmid, .asid, .ipaspace, .address, .end_address_name, .d64, .d128, .ttl, .tg]
  | .TLBIOp_DASID, false =>
      [.ipaspace, .address, .end_address_name, .d64, .d128, .ttl, .tg]
  | .TLBIOp_DVA, false => [.ipaspace, .end_address_name, .d64, .d128, .ttl, .tg]
  | .TLBIOp_IALL, false =>
      [.vmid, .asid, .ipaspace, .address, .end_address_name, .d64, .d128, .ttl, .tg]
  | .TLBIOp_IASID, false =>
      [.ipaspace, .address, .end_address_name, .d64, .d128, .ttl, .tg]
  | .TLBIOp_IPAS2, false => [.asid, .end_address_name, .d64, .d128, .ttl, .tg]
  | .TLBIOp_IVA, false => [.ipaspace, .end_address_name, .d64, .d128, .ttl, .tg]
  | .TLBIOp_PAALL, false =>
      [.from_aarch64, .security, .regime, .vmid, .asid, .ipaspace,
       .address, .end_address_name, .d64, .d128, .ttl, .tg]
  | .TLBIOp_PAALL, true =>
      [.from_aarch64, .security, .regime, .vmid, .asid, .ipaspace,
       .address, .end_address_name, .d64, .d128, .ttl, .tg]
  | .TLBIOp_RPA, false =>
      [.from_aarch64, .security, .regime, .vmid, .asid, .ipaspace,
       .address, .end_address_name, .d64, .d128, .ttl, .tg]
  | .TLBIOp_RPA, true =>
      [.from_aarch64, .security, .regime, .vmid, .asid, .ipaspace,
       .address, .end_address_name, .d64, .d128, .ttl, .tg]
  | .TLBIOp_RVA, true => [.ipaspace, .d64, .d128, .ttl]
  | .TLBIOp_RVAA, true => [.asid, .ipaspace, .d64, .d128, .ttl]
  | .TLBIOp_VA, false => [.ipaspace, .end_address_name, .d64, .d128, .ttl, .tg]
  | .TLBIOp_VA, true => [.ipaspace, .end_address_name, .tg]
  | .TLBIOp_VAA, false => [.asid, .ipaspace, .end_address_name, .d64, .d128, .ttl, .tg]
  | .TLBIOp_VAA, true => [.asid, .ipaspace, .end_address_name, .tg]
  | .TLBIOp_VMALL, false =>
      [.asid, .ipaspace, .address, .end_address_name, .d64, .d128, .ttl, .tg]
  | .TLBIOp_VMALL, true =>
      [.asid, .ipaspace, .address, .end_address_name, .d64, .d128, .ttl, .tg]
  | .TLBIOp_VMALLS12, true =>
      [.asid, .ipaspace, .address, .end_address_name, .d64, .d128, .ttl, .tg]
  | _, _ => []

/-- The observable part of a TLBI event. -/
structure TlbiObs where
  op : TLBIOp
  shareability : Shareability
  level : TLBILevel
  attr : TLBIMemAttr
  from_aarch64 : Option Bool
  security : Option SecurityState
  regime : Option Regime
  vmid : Option (BitVec 16)
  asid : Option (BitVec 16)
  ipaspace : Option PASpace
  address : Option (BitVec 56)
  end_address_name : Option (BitVec 64)
  d64 : Option Bool
  d128 : Option Bool
  ttl : Option (BitVec 4)
  tg : Option (BitVec 2)
  deriving BEq

/-- `some v` unless the field is in the oracle-drawn mask. -/
def keepIf {α : Type} (m : List TlbiField) (f : TlbiField) (v : α) : Option α :=
  if f ∈ m then none else some v

/-- Project a TLBI payload: every masked field becomes `none`. -/
def tlbiObs (i : TLBIInfo) : TlbiObs :=
  let r := i.rec'
  let m := tlbiDrawn r.op r.from_aarch64
  { op := r.op, shareability := i.shareability, level := r.level, attr := r.attr
    from_aarch64 := keepIf m .from_aarch64 r.from_aarch64
    security := keepIf m .security r.security
    regime := keepIf m .regime r.regime
    vmid := keepIf m .vmid r.vmid
    asid := keepIf m .asid r.asid
    ipaspace := keepIf m .ipaspace r.ipaspace
    address := keepIf m .address (r.address.extractLsb' 0 56)
    end_address_name := keepIf m .end_address_name r.end_address_name
    d64 := keepIf m .d64 r.d64
    d128 := keepIf m .d128 r.d128
    ttl := keepIf m .ttl r.ttl
    tg := keepIf m .tg r.tg }

end IsaWitness.Cycle.Proof.User.Maintenance
