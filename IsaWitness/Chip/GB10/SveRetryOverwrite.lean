/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.St1bBrRetryPrefix
public import IsaWitness.Chip.GB10.St1bBiRetryPrefix
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000

private theorem overwrite {bad retry : List (Option Nat × Nat × Bool)} (pre : bad <+: retry) :
    ∀ {α : Type} (project : Option Nat → BitVec 64) (old partialMem finalMem : BitVec 64 → α) (n : Nat),
    let bytes := fun rows : List (Option Nat × Nat × Bool) =>
      (rows.map fun row => (row.2.2,project row.1,row.2.1)).flatMap fun a =>
        (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let copy := fun va : BitVec 64 =>
      if (true,va) ∈ (bytes bad).take n then partialMem va else old va
    ∀ m : Nat, (bytes bad).length ≤ m →
      ∀ va : BitVec 64,
        (if (true,va) ∈ (bytes retry).take m then finalMem va else copy va) =
          (if (true,va) ∈ (bytes retry).take m then finalMem va else old va) ∧
        ((true,va) ∈ bytes bad →
          (if (true,va) ∈ (bytes retry).take m then finalMem va else copy va) = finalMem va) := by
  intro α project old partialMem finalMem n bytes copy m enough va
  have cover : bytes bad ⊆ (bytes retry).take m := by
    obtain ⟨tail,eq⟩ := pre
    have ext : bytes retry = bytes bad ++ bytes tail := by
      unfold bytes
      rw [← eq,List.map_append,List.flatMap_append]
    have sub := (List.take_prefix_take_left (l := bytes retry) enough).subset
    rw [ext,List.take_left] at sub
    rw [ext]
    exact sub
  by_cases h : (true,va) ∈ (bytes retry).take m
  · simp only [ite_eq_left h,and_self,implies_true]
  · have miss : (true,va) ∉ bytes bad := fun seen => h (cover seen)
    have off : (true,va) ∉ (bytes bad).take n := fun seen => miss (List.mem_of_mem_take seen)
    simp only [copy,ite_eq_right h,ite_eq_right off,miss,false_implies,and_self]

open Forms.Sve.St1bBr in
theorem gb10_st1bBr_retry_overwrite {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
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
    let retry := dataVATraceV3 (eventDelta s final)
    let bad := dataVATraceV3 (eventDelta s₂ final₂)
    bad.length < retry.length →
    ∀ {α : Type} (project : Option Nat → BitVec 64) (old partialMem finalMem : BitVec 64 → α) (n : Nat),
    let bytes := fun rows : List (Option Nat × Nat × Bool) =>
      (rows.map fun row => (row.2.2,project row.1,row.2.1)).flatMap fun a =>
        (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let copy := fun va : BitVec 64 =>
      if (true,va) ∈ (bytes bad).take n then partialMem va else old va
    ∀ m : Nat, (bytes bad).length ≤ m →
      ∀ va : BitVec 64,
        (if (true,va) ∈ (bytes retry).take m then finalMem va else copy va) =
          (if (true,va) ∈ (bytes retry).take m then finalMem va else old va) ∧
        ((true,va) ∈ bytes bad →
          (if (true,va) ∈ (bytes retry).take m then finalMem va else copy va) = finalMem va) := by
  intro retry bad longer
  obtain ⟨drawn,sF,sX,z,u,_,va,d,byte,_,pre,nextRow,absent,reach,dec,call⟩ :=
    gb10_st1bBr_retry_prefix H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂
      view₂ hit₂ widthEq ok₂ above start masks positive
  exact overwrite (List.prefix_iff_eq_take.mpr (pre (Nat.le_of_lt longer)).symm)

open Forms.Sve.St1bBi in
theorem gb10_st1bBi_retry_overwrite {real : Type} [SailReal real]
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
    (user : final.regs.PSTATE.EL ≠ EL0)
    (size : lanes x 128 = lanes y 128)
    (start : Sail.BitVec.addInt (Bytes.base x.rn s.regs) (x.imm4.toInt * lanes x 128) =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (y.imm4.toInt * lanes y 128))
    (mask : ∀ i : Nat, i < lanes x 128 →
        Mask.active (pValue (pg x) 16 s.regs) (width x) i =
        Mask.active (pValue (pg y) 16 s₂.regs) (width y) i)
    (pos : 0 < (dataVATraceV3 (eventDelta s final)).length) :
    let retry := dataVATraceV3 (eventDelta s₂ final₂)
    let bad := dataVATraceV3 (eventDelta s final)
    bad.length < retry.length →
    ∀ {α : Type} (project : Option Nat → BitVec 64) (old partialMem finalMem : BitVec 64 → α) (n : Nat),
    let bytes := fun rows : List (Option Nat × Nat × Bool) =>
      (rows.map fun row => (row.2.2,project row.1,row.2.1)).flatMap fun a =>
        (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let copy := fun va : BitVec 64 =>
      if (true,va) ∈ (bytes bad).take n then partialMem va else old va
    ∀ m : Nat, (bytes bad).length ≤ m →
      ∀ va : BitVec 64,
        (if (true,va) ∈ (bytes retry).take m then finalMem va else copy va) =
          (if (true,va) ∈ (bytes retry).take m then finalMem va else old va) ∧
        ((true,va) ∈ bytes bad →
          (if (true,va) ∈ (bytes retry).take m then finalMem va else copy va) = finalMem va) := by
  intro retry bad longer
  obtain ⟨i,drawn,sF,sX,z,u,d,_,reach,dec,absent,call,_,prefixRows,extra⟩ :=
    gb10_st1bBi_retry_prefix H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂
      view₂ hit₂ ok₂ user size start mask pos
  exact overwrite (prefixRows (Nat.le_of_lt longer))

end IsaWitness.Chip.GB10
end
