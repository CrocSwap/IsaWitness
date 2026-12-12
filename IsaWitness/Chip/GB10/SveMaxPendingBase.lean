/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.St1bBrFullTrace
public import IsaWitness.Chip.GB10.St1bBiFullTrace
public import IsaWitness.Chip.GB10.SveMaxPending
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
theorem gb10_st1bBr_max_pending_base {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let retry := dataVATraceV3 (eventDelta s final)
    ∀ project : Option Nat → BitVec 64,
    let accesses := retry.map fun row => (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ∀ (before newMem : BitVec 64 → BitVec 8) (k : Nat) (changed : List (BitVec 64)),
      k < bytes.length → changed.Nodup → changed.length = 15 →
      (∀ va ∈ changed, (if (true,va) ∈ bytes.take k then newMem va else before va) ≠ before va) →
      k = 15 ∧ ∃ x : Fields, encode x = w ∧ lanes x 128 = 16 ∧
      (∀ i : Nat, i < 16 → Mask.active (pValue (pg x) 16 s.regs) (width x) i = true) ∧
      retry.head? = some (some (Sail.BitVec.addInt (Bytes.base x.rn s.regs)
        (offset x.rm s.regs).toNat).toNat,1,true) := by
  intro retry project accesses bytes before newMem k changed strict unique size15 diff
  let pat : Pattern model := ⟨st1bBrKey,st1bBr⟩
  have hp : pat ∈ patterns := by simp [pat,patterns]
  obtain ⟨cut,len,_⟩ := gb10_sve_max_pending H matched host wb aligned view pat hp hit ok
    project before newMem k changed strict unique size15 diff
  have flat : bytes = retry.map (fun row => (row.2.2,project row.1)) :=
    (gb10_sve_byte_cut H matched host wb aligned view pat hp hit ok project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) k).2.1
  have full : retry.length = 16 := by
    change bytes.length = 16 at len
    rw [flat,List.length_map] at len
    exact len
  obtain ⟨_,x,word,_,width16,active,tr⟩ :=
    gb10_st1bBr_full_trace H matched host wb aligned view hit ok full
  refine ⟨cut,x,word,width16,active,?_⟩
  unfold retry
  rw [tr]
  change some (some (Sail.BitVec.addInt (Bytes.base x.rn s.regs)
    ((((offset x.rm s.regs).toNat : Int) + 0) * 1)).toNat,1,true) = _
  rw [Int.add_zero,Int.mul_one]

open Forms.Sve.St1bBi in
theorem gb10_st1bBi_max_pending_base {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let retry := dataVATraceV3 (eventDelta s final)
    ∀ project : Option Nat → BitVec 64,
    let accesses := retry.map fun row => (row.2.2,project row.1,row.2.1)
    let bytes := accesses.flatMap fun a =>
      (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    ∀ (before newMem : BitVec 64 → BitVec 8) (k : Nat) (changed : List (BitVec 64)),
      k < bytes.length → changed.Nodup → changed.length = 15 →
      (∀ va ∈ changed, (if (true,va) ∈ bytes.take k then newMem va else before va) ≠ before va) →
      k = 15 ∧ ∃ x : Fields, encode x = w ∧ lanes x 128 = 16 ∧
      (∀ i : Nat, i < 16 → Mask.active (pValue (pg x) 16 s.regs) (width x) i = true) ∧
      retry.head? = some (some (Sail.BitVec.addInt (Bytes.base x.rn s.regs)
        (x.imm4.toInt * 16)).toNat,1,true) := by
  intro retry project accesses bytes before newMem k changed strict unique size15 diff
  let pat : Pattern model := ⟨st1bBiKey,st1bBi⟩
  have hp : pat ∈ patterns := by simp [pat,patterns]
  obtain ⟨cut,len,_⟩ := gb10_sve_max_pending H matched host wb aligned view pat hp hit ok
    project before newMem k changed strict unique size15 diff
  have flat : bytes = retry.map (fun row => (row.2.2,project row.1)) :=
    (gb10_sve_byte_cut H matched host wb aligned view pat hp hit ok project
      (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) k).2.1
  have full : retry.length = 16 := by
    change bytes.length = 16 at len
    rw [flat,List.length_map] at len
    exact len
  obtain ⟨_,_,x,word,width16,active,tr⟩ :=
    gb10_st1bBi_full_trace H matched aligned view host wb hit ok full
  refine ⟨cut,x,word,width16,active,?_⟩
  unfold retry
  rw [tr]
  change some (some (Sail.BitVec.addInt (Bytes.base x.rn s.regs)
    ((x.imm4.toInt * 16 + 0) * 1)).toNat,1,true) = _
  rw [Int.add_zero,Int.mul_one]

end IsaWitness.Chip.GB10
end
