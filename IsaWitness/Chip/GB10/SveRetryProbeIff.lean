/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveProbeReconstruct
public import IsaWitness.Chip.GB10.SveRetryPending
public import IsaWitness.Chip.GB10.St1bBiNextFault
import all IsaWitness.Std.Forms.Sve.Bytes.Store
import IsaWitness.Std.Forms.Sve.St1bBi.Access
public import IsaWitness.Chip.GB10.St1bBiSpEvents
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Chip.GB10.St1bBiEqualFault
public import IsaWitness.Chip.GB10.St1bBiShortMask
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public import IsaWitness.Chip.GB10.St1bBiRetryPrefix
public import IsaWitness.Chip.GB10.St1bBrRetryPrefix
public import IsaWitness.Chip.GB10.SveStoreNoRead
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open Forms.Sve Forms.Sve.Bytes SimdLength Leak
open scoped List
set_option autoImplicit false

section
open Forms.Sve.St1bBi
theorem gb10_st1bBi_retry_probe_iff {real : Type} [SailReal real]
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
    (pos : 0 < (dataVATraceV3 (eventDelta s final)).length)
    (later : (dataVATraceV3 (eventDelta s final)).length <
      (dataVATraceV3 (eventDelta s₂ final₂)).length) :
    let bad := dataVATraceV3 (eventDelta s final)
    let retry := dataVATraceV3 (eventDelta s₂ final₂)
    let project := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
    let flat := fun rs : List (Option Nat × Nat × Bool) =>
      (rs.map fun r => (r.2.2,project r.1,r.2.1)).flatMap fun a =>
        (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let probe := fun rs (k : Nat) (va : BitVec 64) =>
      if (true,va) ∈ (flat rs).take k then 1#8 else 0#8
    ∀ k, probe bad k = probe retry k ↔ k ≤ bad.length := by
  intro bad retry project flat probe k
  let pat : Pattern model := ⟨st1bBiKey,st1bBi⟩
  have hp : pat ∈ patterns := by simp [pat,patterns]
  have pre : flat bad <+: flat retry :=
    (gb10_st1bBi_retry_pending H matched host wb aligned view hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂ user size start mask pos later project).1
  constructor
  · intro equal
    have rows := ((gb10_sve_probe_reconstruct H matched host wb aligned view pat hp hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ pat hp hit₂ ok₂ (.inr rfl) (.inr rfl) k k).mp equal).2
    have len := congrArg List.length rows
    simp only [List.length_take,List.length_map] at len
    unfold bad
    omega
  intro le
  have length : (flat bad).length = bad.length := by
    have e : flat bad = bad.map (fun row => (row.2.2,project row.1)) :=
      (gb10_sve_byte_cut H matched host wb aligned view pat hp hit ok project
        (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
        (fun _ _ _ _ => rfl) k).2.1
    rw [e,List.length_map]
  have eq := congrArg (List.take k) (List.prefix_iff_eq_take.mp pre)
  rw [List.take_take,length,Nat.min_eq_left le] at eq
  unfold probe
  rw [eq]
end

section
open Forms.Sve.St1bBr
theorem gb10_st1bBr_retry_probe_iff {real : Type} [SailReal real]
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
    (positive : 0 < (dataVATraceV3 (eventDelta s₂ final₂)).length)
    (later : (dataVATraceV3 (eventDelta s₂ final₂)).length <
      (dataVATraceV3 (eventDelta s final)).length) :
    let bad := dataVATraceV3 (eventDelta s₂ final₂)
    let retry := dataVATraceV3 (eventDelta s final)
    let project := fun a : Option Nat => BitVec.ofNat 64 (a.getD 0)
    let flat := fun rs : List (Option Nat × Nat × Bool) =>
      (rs.map fun r => (r.2.2,project r.1,r.2.1)).flatMap fun a =>
        (List.range a.2.2).map fun i => (a.1,a.2.1 + BitVec.ofNat 64 i)
    let probe := fun rs (k : Nat) (va : BitVec 64) =>
      if (true,va) ∈ (flat rs).take k then 1#8 else 0#8
    ∀ k, probe bad k = probe retry k ↔ k ≤ bad.length := by
  intro bad retry project flat probe k
  let pat : Pattern model := ⟨st1bBrKey,st1bBr⟩
  have hp : pat ∈ patterns := by simp [pat,patterns]
  have pre : flat bad <+: flat retry :=
    (gb10_st1bBr_retry_pending H matched host wb aligned view hit ok
      H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ widthEq ok₂ above start masks positive later project).1
  constructor
  · intro equal
    have rows := ((gb10_sve_probe_reconstruct H₂ matched₂ host₂ wb₂ aligned₂ view₂ pat hp hit₂ ok₂
      H matched host wb aligned view pat hp hit ok (.inl rfl) (.inl rfl) k k).mp equal).2
    have len := congrArg List.length rows
    simp only [List.length_take,List.length_map] at len
    unfold bad
    omega
  intro le
  have length : (flat bad).length = bad.length := by
    have e : flat bad = bad.map (fun row => (row.2.2,project row.1)) :=
      (gb10_sve_byte_cut H₂ matched₂ host₂ wb₂ aligned₂ view₂ pat hp hit₂ ok₂ project
        (fun xs n => xs.take n) (fun n => by simp) (fun _ _ _ => rfl)
        (fun _ _ _ _ => rfl) k).2.1
    rw [e,List.length_map]
  have eq := congrArg (List.take k) (List.prefix_iff_eq_take.mp pre)
  rw [List.take_take,length,Nat.min_eq_left le] at eq
  unfold probe
  rw [eq]
end

end IsaWitness.Chip.GB10
end
