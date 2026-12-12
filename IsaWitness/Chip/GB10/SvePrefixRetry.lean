/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiFirstExtra
public import IsaWitness.Chip.GB10.St1bBrFirstExtra
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open Forms.Sve Forms.Sve.Bytes Leak
set_option autoImplicit false
set_option maxRecDepth 15000

private theorem copy_retry {bad retry suffix : List (Option Nat × Nat × Bool)}
    (ext : retry = bad ++ suffix) :
    ∀ {α : Type} (project : Option Nat → BitVec 64) (old partialMem finalMem : BitVec 64 → α) (n : Nat),
    let bytes := fun rows : List (Option Nat × Nat × Bool) =>
      (rows.map fun row => (row.2.2,project row.1,row.2.1)).flatMap fun a =>
        (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let copy := fun va : BitVec 64 =>
      if (true,va) ∈ (bytes bad).take n then partialMem va else old va
    ∀ va : BitVec 64,
      (if (true,va) ∈ bytes retry then finalMem va else copy va) =
        (if (true,va) ∈ bytes retry then finalMem va else old va) := by
  intro α project old partialMem finalMem n bytes copy va
  have append : bytes retry = bytes bad ++ bytes suffix := by
    unfold bytes
    rw [ext,List.map_append,List.flatMap_append]
  by_cases h : (true,va) ∈ bytes retry
  · simp only [ite_eq_left h]
  · have missing : (true,va) ∉ (bytes bad).take n := by
      intro seen
      apply h
      rw [append]
      exact List.mem_append_left _ (List.mem_of_mem_take seen)
    simp only [copy,ite_eq_right h,ite_eq_right missing]

section
open Forms.Sve.St1bBi
theorem gb10_st1bBi_prefix_retry {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {y : Fields}
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode y))
    (hit₂ : (encode y) &&& st1bBi.mask = st1bBi.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (user : final.regs.PSTATE.EL ≠ EL0) (user₂ : final₂.regs.PSTATE.EL = EL0)
    (size : lanes x 128 = lanes y 128)
    (start : Sail.BitVec.addInt (Bytes.base x.rn s.regs) (x.imm4.toInt * lanes x 128) =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (y.imm4.toInt * lanes y 128))
    (mask : ∀ i : Nat, i < lanes x 128 →
        Mask.active (pValue (pg x) 16 s.regs) (width x) i =
        Mask.active (pValue (pg y) 16 s₂.regs) (width y) i)
    (pos : 0 < (dataVATraceV3 (eventDelta s final)).length) :
    let bad := dataVATraceV3 (eventDelta s final)
    let retry := dataVATraceV3 (eventDelta s₂ final₂)
    ∀ {α : Type} (project : Option Nat → BitVec 64) (old partialMem finalMem : BitVec 64 → α) (n : Nat),
    let bytes := fun rows : List (Option Nat × Nat × Bool) =>
      (rows.map fun row => (row.2.2,project row.1,row.2.1)).flatMap fun a =>
        (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let copy := fun va : BitVec 64 =>
      if (true,va) ∈ (bytes bad).take n then partialMem va else old va
    ∀ va : BitVec 64,
      (if (true,va) ∈ bytes retry then finalMem va else copy va) =
        (if (true,va) ∈ bytes retry then finalMem va else old va) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ext⟩ := gb10_st1bBi_first_extra H matched host wb aligned view hit ok
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂ user user₂ size start mask pos
  exact copy_retry ext
end

section
open Forms.Sve.St1bBr
theorem gb10_st1bBr_prefix_retry {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0)
    {y : Fields}
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode y))
    (hit₂ : (encode y) &&& st1bBr.mask = st1bBr.value)
    (widthEq : width x = width y)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (above : final₂.regs.PSTATE.EL ≠ EL0)
    (start : Sail.BitVec.addInt (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (offset y.rm s₂.regs).toNat)
    (masks : ∀ i : Nat, i < lanes x 128 →
      Mask.active (pValue (pg x) 16 s.regs) (width x) i =
      Mask.active (pValue (pg y) 16 s₂.regs) (width y) i)
    (positive : 0 < (dataVATraceV3 (eventDelta s₂ final₂)).length) :
    let bad := dataVATraceV3 (eventDelta s₂ final₂)
    let retry := dataVATraceV3 (eventDelta s final)
    ∀ {α : Type} (project : Option Nat → BitVec 64) (old partialMem finalMem : BitVec 64 → α) (n : Nat),
    let bytes := fun rows : List (Option Nat × Nat × Bool) =>
      (rows.map fun row => (row.2.2,project row.1,row.2.1)).flatMap fun a =>
        (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let copy := fun va : BitVec 64 =>
      if (true,va) ∈ (bytes bad).take n then partialMem va else old va
    ∀ va : BitVec 64,
      (if (true,va) ∈ bytes retry then finalMem va else copy va) =
        (if (true,va) ∈ bytes retry then finalMem va else old va) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ext,_⟩ := gb10_st1bBr_first_extra H matched host wb aligned view hit ok user
    H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ widthEq ok₂ above start masks positive
  exact copy_retry ext
end

end IsaWitness.Chip.GB10
end
