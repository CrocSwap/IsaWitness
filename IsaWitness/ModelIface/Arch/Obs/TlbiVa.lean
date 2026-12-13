/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Shadow.Tlbi
public import IsaWitness.ModelIface.Arch.Obs.Tlbi

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# DRAW-LEAK closed for `TLBI VA` (v2.5)

`AArch64_TLBI_VA` reports a record whose `ipaspace`, `end_address_name` and `tg` are oracle draws.
Its observation
(`tlbiObs`) drops exactly those, so two runs from any states at EL1-3 push events with the same
observation.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Shadow

namespace IsaWitness.Std.Obs

omit hMF in
/-- The record `AArch64_TLBI_VA` reports, with its three oracle-drawn fields (`ipaspace`,
`end_address_name`,
`tg`) as parameters. -/
def vaRec (ip : PASpace) (ea : BitVec 64) (tg : BitVec 2) (sec : SecurityState) (reg : Regime) (vmid
    : BitVec 16)
    (lv : TLBILevel) (attr : TLBIMemAttr) (xt : BitVec 64) : TLBIRecord :=
  { op := .TLBIOp_VA, from_aarch64 := true, security := sec, regime := reg, vmid := vmid,
    asid := Sail.BitVec.extractLsb xt 63 48, level := lv, attr := attr, ipaspace := ip,
    address := Sail.BitVec.zeroExtend ((Sail.BitVec.extractLsb xt 43 0) +++ (Zeros (n := 12))) 64,
    end_address_name := ea, d64 := true,
    d128 := (if (((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb xt
        47 44) 3 2))
        == (0b00#2 : (BitVec 2))) : Bool) then true else false : Bool),
    ttl := Sail.BitVec.extractLsb xt 47 44, tg := tg }

/-- The projection of the VA record does not depend on its drawn fields. -/
theorem vaRec_obs (ip ip' ea ea' tg tg' sec reg vmid lv attr xt) (sh : Shareability) :
    tlbiObs { rec' := vaRec ip ea tg sec reg vmid lv attr xt, shareability := sh } =
      tlbiObs { rec' := vaRec ip' ea' tg' sec reg vmid lv attr xt, shareability := sh } := by
  simp only [tlbiObs, vaRec, tlbiDrawn, keepIf]
  simp [List.mem_cons]

/-- At EL1-3, `TLBI VA` pushes one TLBI event whose record is `vaRec` for some drawn values. -/
theorem tlbiVa_event_vaRec (s : State) (sec : SecurityState) (reg : Regime) (vmid : BitVec 16)
    (sh : Shareability) (lv : TLBILevel) (attr : TLBIMemAttr) (xt : BitVec 64)
    (hEL : s.regs.PSTATE.EL = 3#2 ∨ s.regs.PSTATE.EL = 2#2 ∨ s.regs.PSTATE.EL = 1#2) :
    ∃ u ip ea tg, AArch64_TLBI_VA sec reg vmid sh lv attr xt s = .ok () u ∧
      u.events = s.events.push
        (Event.tlbi { rec' := vaRec ip ea tg sec reg vmid lv attr xt, shareability := sh }) := by
  rw [tlbiVa_spec]
  split
  · exact ⟨_, _, _, _, rfl, rfl⟩
  · contradiction

/-- DRAW-LEAK closed for `TLBI VA`: from any two states at EL1-3 (any oracle), the pushed events
have the same
observation. -/
theorem tlbiVa_obs_oracle (s t : State) (sec : SecurityState) (reg : Regime) (vmid : BitVec 16)
    (sh : Shareability) (lv : TLBILevel) (attr : TLBIMemAttr) (xt : BitVec 64)
    (hs : s.regs.PSTATE.EL = 3#2 ∨ s.regs.PSTATE.EL = 2#2 ∨ s.regs.PSTATE.EL = 1#2)
    (ht : t.regs.PSTATE.EL = 3#2 ∨ t.regs.PSTATE.EL = 2#2 ∨ t.regs.PSTATE.EL = 1#2) :
    ∃ u v i j, AArch64_TLBI_VA sec reg vmid sh lv attr xt s = .ok () u ∧
      AArch64_TLBI_VA sec reg vmid sh lv attr xt t = .ok () v ∧
      u.events = s.events.push (Event.tlbi i) ∧ v.events = t.events.push (Event.tlbi j) ∧
      tlbiObs i = tlbiObs j := by
  obtain ⟨u, ip, ea, tg, hu, he⟩ := tlbiVa_event_vaRec s sec reg vmid sh lv attr xt hs
  obtain ⟨v, ip', ea', tg', hv, he'⟩ := tlbiVa_event_vaRec t sec reg vmid sh lv attr xt ht
  exact ⟨u, v, _, _, hu, hv, he, he', vaRec_obs ip ip' ea ea' tg tg' sec reg vmid lv attr xt sh⟩

end IsaWitness.Std.Obs
