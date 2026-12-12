/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.Ld1bBrRetryPrefix
public import IsaWitness.Chip.GB10.Ld1bBiRetryPrefix
public import IsaWitness.Chip.GB10.SveReadPrefixMem
public import IsaWitness.Chip.GB10.SvePendingGap
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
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

open Forms.Sve.Ld1bBr in
theorem gb10_ld1bBr_load_pending {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& ld1bBr.mask = ld1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {y : Fields}
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode y))
    (hit₂ : (encode y) &&& ld1bBr.mask = ld1bBr.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (user : final.regs.PSTATE.EL ≠ EL0)
    (start : Sail.BitVec.addInt (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (offset y.rm s₂.regs).toNat)
    (mask : ∀ i : Nat, i < 16 → Mask.active (pValue (pg x) 16 s.regs) 8 i =
      Mask.active (pValue (pg y) 16 s₂.regs) 8 i)
    (pos : 0 < (dataVATraceV3 (eventDelta s final)).length)
    (later : (dataVATraceV3 (eventDelta s final)).length <
      (dataVATraceV3 (eventDelta s₂ final₂)).length) :
    let rows := dataVATraceV3 (eventDelta s final)
    let retry := dataVATraceV3 (eventDelta s₂ final₂)
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      ∀ project : Option Nat → BitVec 64,
      let bytes := fun rs : List (Option Nat × Nat × Bool) =>
        (rs.map fun r => (r.2.2,project r.1,r.2.1)).flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      (bytes retry).take rows.length = bytes rows ∧
      (bytes retry)[rows.length]? = some (false,project (some va.toNat)) ∧
      (bytes rows).length < (bytes retry).length ∧
      ∀ (α : Type) (mem new : BitVec 64 → α),
        (fun a => if (true,a) ∈ (bytes retry).take rows.length then new a else mem a) = mem := by
  intro rows retry
  obtain ⟨va,_,_,_,_,z,u,_,d,_,_,cross,_,_,_,_,call⟩ :=
    gb10_ld1bBr_retry_prefix H₂ matched₂ aligned₂ view₂ host₂ wb₂ hit₂ ok₂ y rfl
      H matched aligned view host wb hit ok user x rfl start.symm (fun i h => (mask i h).symm) pos
  obtain ⟨tail,ext⟩ := cross later
  have eq : retry = rows ++ (some va.toNat,1,false) :: tail := ext
  refine ⟨va,u,z,d,call,?_⟩
  intro project bytes
  let p : Pattern model := ⟨ld1bBrKey,ld1bBr⟩
  have hp : p ∈ patterns := by simp [p,patterns]
  let obs := fun r : Option Nat × Nat × Bool => (r.2.2,project r.1)
  have one : bytes rows = rows.map obs :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) rows.length).2.1
  have two : bytes retry = retry.map obs :=
    (gb10_sve_byte_cut H₂ matched₂ host₂ wb₂ aligned₂ view₂ p hp hit₂ ok₂ project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) rows.length).2.1
  refine ⟨?_,?_,?_,?_⟩
  · rw [one,two,eq,← List.map_take,List.take_left]
  · rw [two,eq,List.map_append,List.getElem?_append_right (by simp)]
    simp [obs]
  · rw [one,two,List.length_map,List.length_map]
    exact later
  · intro α mem new
    exact gb10_sve_read_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p hp hit₂ ok₂
      (Or.inl rfl) project rows.length α mem new

open Forms.Sve.Ld1bBi in
theorem gb10_ld1bBi_load_pending {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {y : Fields}
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode y))
    (hit₂ : (encode y) &&& ld1bBi.mask = ld1bBi.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (user : final.regs.PSTATE.EL ≠ EL0)
    (start : Sail.BitVec.addInt (Bytes.base x.rn s.regs) (x.imm4.toInt * 16) =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (y.imm4.toInt * 16))
    (mask : ∀ i : Nat, i < 16 →
        Mask.active (pValue (pg x) 16 s.regs) 8 i =
        Mask.active (pValue (pg y) 16 s₂.regs) 8 i)
    (pos : 0 < (dataVATraceV3 (eventDelta s final)).length)
    (later : (dataVATraceV3 (eventDelta s final)).length <
      (dataVATraceV3 (eventDelta s₂ final₂)).length) :
    let rows := dataVATraceV3 (eventDelta s final)
    let retry := dataVATraceV3 (eventDelta s₂ final₂)
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      ∀ project : Option Nat → BitVec 64,
      let bytes := fun rs : List (Option Nat × Nat × Bool) =>
        (rs.map fun r => (r.2.2,project r.1,r.2.1)).flatMap fun a =>
          (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
      (bytes retry).take rows.length = bytes rows ∧
      (bytes retry)[rows.length]? = some (false,project (some va.toNat)) ∧
      (bytes rows).length < (bytes retry).length ∧
      ∀ (α : Type) (mem new : BitVec 64 → α),
        (fun a => if (true,a) ∈ (bytes retry).take rows.length then new a else mem a) = mem := by
  intro rows retry
  obtain ⟨i,_,_,_,z,u,d,tail,_,_,_,call,ext⟩ :=
    gb10_ld1bBi_retry_prefix H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂
      aligned₂ view₂ hit₂ ok₂ user start mask pos later
  let va := address x.imm4.toInt 16 (Bytes.base x.rn s.regs) i
  have eq : retry = rows ++ (some va.toNat,1,false) :: tail := ext
  refine ⟨va,u,z,d,call,?_⟩
  intro project bytes
  let p : Pattern model := ⟨ld1bBiKey,ld1bBi⟩
  have hp : p ∈ patterns := by simp [p,patterns]
  let obs := fun r : Option Nat × Nat × Bool => (r.2.2,project r.1)
  have one : bytes rows = rows.map obs :=
    (gb10_sve_byte_cut H matched host wb aligned view p hp hit ok project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) rows.length).2.1
  have two : bytes retry = retry.map obs :=
    (gb10_sve_byte_cut H₂ matched₂ host₂ wb₂ aligned₂ view₂ p hp hit₂ ok₂ project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) rows.length).2.1
  refine ⟨?_,?_,?_,?_⟩
  · rw [one,two,eq,← List.map_take,List.take_left]
  · rw [two,eq,List.map_append,List.getElem?_append_right (by simp)]
    simp [obs]
  · rw [one,two,List.length_map,List.length_map]
    exact later
  · intro α mem new
    exact gb10_sve_read_prefix_mem H₂ matched₂ host₂ wb₂ aligned₂ view₂ p hp hit₂ ok₂
      (Or.inr rfl) project rows.length α mem new

end IsaWitness.Chip.GB10
end
