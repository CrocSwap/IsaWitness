/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveRepeatedFault
import all IsaWitness.Std.Forms.Sve.Bytes.Store
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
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

private theorem commute_peer (bad retry : List (Option Nat × Nat × Bool))
    (va : BitVec 64) (same : bad = retry) :
      ∀ (before peer payload : BitVec 64 → BitVec 8) (locations : List (BitVec 64)),
      let addresses := fun rs : List (Option Nat × Nat × Bool) =>
        rs.map fun r => BitVec.ofNat 64 (r.1.getD 0)
      let update := fun (mem : BitVec 64 → BitVec 8) a => if a ∈ locations then peer a else mem a
      let copy := fun (rs : List (Option Nat × Nat × Bool)) (k : Nat) (mem : BitVec 64 → BitVec 8) a =>
        if a ∈ (addresses rs).take k then payload a else mem a
      va ∉ locations → (∀ a ∈ addresses bad, a ∉ locations) →
      update before va = before va ∧
      ∀ k, copy retry k (update before) = update (copy bad k before) := by
  intro before peer payload locations addresses update copy untouched apart
  refine ⟨by simp [update,untouched],?_⟩
  intro k
  rw [← same]
  funext a
  by_cases seen : a ∈ (addresses bad).take k
  · have safe := apart a (List.mem_of_mem_take seen)
    simp [copy,update,seen,safe]
  · simp [copy,update,seen]

open Forms.Sve.St1bBr in
theorem gb10_st1bBr_stall_peer {real : Type} [SailReal real]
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
    final.regs.PSTATE.EL ≠ EL0 →
    0 < bad.length →
    let enabled := (List.range' 0 (lanes x 128)).filter fun i : Nat =>
      Mask.active (pValue (pg x) 16 s.regs) (width x) i
    let other := (List.range' 0 (lanes y 128)).filter fun i : Nat =>
      Mask.active (pValue (pg y) 16 s₂.regs) (width y) i
    bad = retry ∧
    ∃ (i : Nat) (va : BitVec 64) (u z v t : State) (d e : AccessDescriptor) (b₁ b₂ : BitVec 8),
      (enabled.drop bad.length).head? = some i ∧ (other.drop retry.length).head? = some i ∧
      address (Bytes.base x.rn s.regs,offset x.rm s.regs) i = va ∧ address (Bytes.base y.rn s₂.regs,offset y.rm s₂.regs) i = va ∧
      Mem_set va 1 d b₁ u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set va 1 e b₂ v = .error (.User (.Error_ExceptionTaken ())) t ∧
      ∀ (before peer payload : BitVec 64 → BitVec 8) (locations : List (BitVec 64)),
      let addresses := fun rs : List (Option Nat × Nat × Bool) =>
        rs.map fun r => BitVec.ofNat 64 (r.1.getD 0)
      let update := fun (mem : BitVec 64 → BitVec 8) a => if a ∈ locations then peer a else mem a
      let copy := fun (rs : List (Option Nat × Nat × Bool)) (k : Nat) (mem : BitVec 64 → BitVec 8) a =>
        if a ∈ (addresses rs).take k then payload a else mem a
      va ∉ locations → (∀ a ∈ addresses bad, a ∉ locations) →
      update before va = before va ∧
      ∀ k, copy retry k (update before) = update (copy bad k before) := by
  intro retry bad count failed positive enabled other
  obtain ⟨same,i,va,u,z,v,t,d,e,b₁,b₂,h₁,h₂,a₁,a₂,c₁,c₂⟩ :=
    gb10_st1bBr_repeated_fault H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂
      aligned₂ view₂ hit₂ widthEq ok₂ above start masks count failed positive
  refine ⟨same,i,va,u,z,v,t,d,e,b₁,b₂,h₁,h₂,a₁,a₂,c₁,c₂,?_⟩
  exact commute_peer bad retry va same

open Forms.Sve.St1bBi in
theorem gb10_st1bBi_stall_peer {real : Type} [SailReal real]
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
    final₂.regs.PSTATE.EL ≠ EL0 →
    0 < bad.length →
    let enabled := (List.range' 0 (lanes x 128)).filter fun i : Nat =>
      Mask.active (pValue (pg x) 16 s.regs) (width x) i
    let other := (List.range' 0 (lanes y 128)).filter fun i : Nat =>
      Mask.active (pValue (pg y) 16 s₂.regs) (width y) i
    bad = retry ∧
    ∃ (i : Nat) (va : BitVec 64) (u z v t : State) (d e : AccessDescriptor) (b₁ b₂ : BitVec 8),
      (enabled.drop bad.length).head? = some i ∧ (other.drop retry.length).head? = some i ∧
      address x.imm4.toInt (lanes x 128) (Bytes.base x.rn s.regs) i = va ∧ address y.imm4.toInt (lanes y 128) (Bytes.base y.rn s₂.regs) i = va ∧
      Mem_set va 1 d b₁ u = .error (.User (.Error_ExceptionTaken ())) z ∧
      Mem_set va 1 e b₂ v = .error (.User (.Error_ExceptionTaken ())) t ∧
      ∀ (before peer payload : BitVec 64 → BitVec 8) (locations : List (BitVec 64)),
      let addresses := fun rs : List (Option Nat × Nat × Bool) =>
        rs.map fun r => BitVec.ofNat 64 (r.1.getD 0)
      let update := fun (mem : BitVec 64 → BitVec 8) a => if a ∈ locations then peer a else mem a
      let copy := fun (rs : List (Option Nat × Nat × Bool)) (k : Nat) (mem : BitVec 64 → BitVec 8) a =>
        if a ∈ (addresses rs).take k then payload a else mem a
      va ∉ locations → (∀ a ∈ addresses bad, a ∉ locations) →
      update before va = before va ∧
      ∀ k, copy retry k (update before) = update (copy bad k before) := by
  intro retry bad count failed positive enabled other
  obtain ⟨same,i,va,u,z,v,t,d,e,b₁,b₂,h₁,h₂,a₁,a₂,c₁,c₂⟩ :=
    gb10_st1bBi_repeated_fault H matched host wb aligned view hit ok H₂ matched₂ host₂ wb₂
      aligned₂ view₂ hit₂ ok₂ user size start mask count failed positive
  refine ⟨same,i,va,u,z,v,t,d,e,b₁,b₂,h₁,h₂,a₁,a₂,c₁,c₂,?_⟩
  exact commute_peer bad retry va same

end IsaWitness.Chip.GB10
end
