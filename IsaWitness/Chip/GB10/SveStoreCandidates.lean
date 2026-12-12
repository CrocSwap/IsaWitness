/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreIndex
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
theorem gb10_sve_store_candidates {real : Type} [SailReal real]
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
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8),
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      ∀ i (h : i < rows.length),
        let offsets := List.range' (rows.length - i) (16 - rows.length)
        let candidates := offsets.map fun k => BitVec.ofNat 64 k + addr rows[i]
        va ∈ candidates ∧ candidates.Nodup ∧ candidates.length = 16 - rows.length := by
  intro above pos isStore rows addr
  obtain ⟨va,u,z,d,byte,call,bounds⟩ :=
    gb10_sve_store_index H matched host wb aligned view p hp hit ok above pos isStore
  refine ⟨va,u,z,d,byte,call,?_⟩
  intro i h offsets candidates
  let gap := (va - addr rows[i]).toNat
  have lim : rows.length - i ≤ gap ∧ gap + i ≤ 15 := bounds i h
  have total : rows.length ≤ 15 := by omega
  have valid (k) : k ∈ offsets ↔ rows.length - i ≤ k ∧ k + i ≤ 15 := by
    unfold offsets
    rw [List.mem_range'_1]
    omega
  refine ⟨List.mem_map.mpr ⟨gap,(valid gap).mpr lim,?_⟩,?_,?_⟩
  · simp only [gap,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.sub_add_cancel]
  · apply List.pairwise_map.mpr
    have nd : offsets.Nodup := List.nodup_range'
    apply nd.imp_of_mem
    intro a b ha hb ne eq
    have la := (valid a).mp ha
    have lb := (valid b).mp hb
    have numeric := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at numeric
    have base := (addr rows[i]).isLt
    omega
  · simp [candidates,offsets]

end IsaWitness.Chip.GB10
end
