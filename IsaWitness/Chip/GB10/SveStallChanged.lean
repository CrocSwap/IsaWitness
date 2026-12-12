/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.SveEqualRetry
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

open Forms.Sve.St1bBr in
theorem gb10_st1bBr_stall_changed {real : Type} [SailReal real]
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
      Mask.active (pValue (pg y) 16 s₂.regs) (width y) i) :
    let retry := dataVATraceV3 (eventDelta s final)
    let bad := dataVATraceV3 (eventDelta s₂ final₂)
    bad.length = retry.length →
    bad = retry ∧
    ∀ {α : Type} (project : Option Nat → BitVec 64) (old first next : BitVec 64 → α) (n : Nat),
      let bytes := fun rows : List (Option Nat × Nat × Bool) =>
        let accesses := rows.map fun row => (row.2.2,project row.1,row.2.1)
        accesses.flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      let copy := fun rows (before payload : BitVec 64 → α) (va : BitVec 64) =>
        if (true,va) ∈ (bytes rows).take n then payload va else before va
      let prior := copy bad old first
      copy retry prior next ≠ prior ↔
        ∃ va, (true,va) ∈ (bytes bad).take n ∧ next va ≠ first va := by
  intro retry bad count
  have same : bad = retry :=
    (gb10_st1bBr_equal_retry H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂
      view₂ hit₂ widthEq ok₂ above start masks count).1
  refine ⟨same,?_⟩
  intro α project old first next n bytes copy prior
  rw [← same]
  constructor
  · intro different
    apply Classical.byContradiction
    intro none
    apply different
    funext va
    by_cases h : (true,va) ∈ (bytes bad).take n
    · have eq : next va = first va := Classical.byContradiction (fun ne => none ⟨va,h,ne⟩)
      simp only [prior,copy,ite_eq_left h,eq]
    · exact ite_eq_right h
  · rintro ⟨va,h,ne⟩ eq
    apply ne
    have point := congrFun eq va
    simpa only [prior,copy,ite_eq_left h] using point

open Forms.Sve.St1bBi in
theorem gb10_st1bBi_stall_changed {real : Type} [SailReal real]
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
        Mask.active (pValue (pg y) 16 s₂.regs) (width y) i) :
    let retry := dataVATraceV3 (eventDelta s₂ final₂)
    let bad := dataVATraceV3 (eventDelta s final)
    bad.length = retry.length →
    bad = retry ∧
    ∀ {α : Type} (project : Option Nat → BitVec 64) (old first next : BitVec 64 → α) (n : Nat),
      let bytes := fun rows : List (Option Nat × Nat × Bool) =>
        let accesses := rows.map fun row => (row.2.2,project row.1,row.2.1)
        accesses.flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      let copy := fun rows (before payload : BitVec 64 → α) (va : BitVec 64) =>
        if (true,va) ∈ (bytes rows).take n then payload va else before va
      let prior := copy bad old first
      copy retry prior next ≠ prior ↔
        ∃ va, (true,va) ∈ (bytes bad).take n ∧ next va ≠ first va := by
  intro retry bad count
  have same : bad = retry :=
    (gb10_st1bBi_equal_retry H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂ aligned₂
      view₂ hit₂ ok₂ user size start mask count).1
  refine ⟨same,?_⟩
  intro α project old first next n bytes copy prior
  rw [← same]
  constructor
  · intro different
    apply Classical.byContradiction
    intro none
    apply different
    funext va
    by_cases h : (true,va) ∈ (bytes bad).take n
    · have eq : next va = first va := Classical.byContradiction (fun ne => none ⟨va,h,ne⟩)
      simp only [prior,copy,ite_eq_left h,eq]
    · exact ite_eq_right h
  · rintro ⟨va,h,ne⟩ eq
    apply ne
    have point := congrFun eq va
    simpa only [prior,copy,ite_eq_left h] using point

end IsaWitness.Chip.GB10
end
