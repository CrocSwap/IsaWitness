/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNearestStore
public import IsaWitness.Chip.GB10.SveTraceDistance
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.OutcomeDefs
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_page_distance_iff {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8), ∃ pre last,
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      rows = pre ++ [last] ∧
      ((∃ r ∈ rows, (addr r).toNat / 4096 = va.toNat / 4096) ↔
        (va - addr last).toNat ≤ va.toNat % 4096) := by
  intro above pos store rows addr
  obtain ⟨va,u,z,d,byte,pre,last,call,decomp,near,closest⟩ :=
    gb10_sve_nearest_store H matched host wb aligned view p hp hit ok above pos store
  change rows = pre ++ [last] at decomp
  have lastMem : last ∈ rows := by rw [decomp]; simp
  refine ⟨va,u,z,d,byte,pre,last,call,decomp,?_⟩
  have limit : (va - addr last).toNat ≤ 15 := (near _ lastMem).2
  have criterion (v : BitVec 64) (bound : (va - v).toNat ≤ 15) :
      v.toNat / 4096 = va.toNat / 4096 ↔ (va - v).toNat ≤ va.toNat % 4096 := by
    rw [BitVec.toNat_sub] at bound ⊢
    have a := va.isLt
    have b := v.isLt
    omega
  constructor
  · rintro ⟨r,mem,same⟩
    have hitPage := (criterion (addr r) (near r mem).2).mp same
    rw [decomp] at mem
    rcases List.mem_append.mp mem with prev | single
    · exact Nat.le_trans (Nat.le_of_lt (closest r prev)) hitPage
    rwa [List.mem_singleton.mp single] at hitPage
  · intro small
    exact ⟨last,lastMem,(criterion (addr last) limit).mpr small⟩

end IsaWitness.Chip.GB10
end
