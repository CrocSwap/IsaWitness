/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNearestStore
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
private theorem gaps (a b f : BitVec 64)
    (one : 0 < (f - a).toNat ∧ (f - a).toNat ≤ 15)
    (two : 0 < (f - b).toNat ∧ (f - b).toNat ≤ 15) :
    let span := min (b - a).toNat (a - b).toNat
    let later := if (b - a).toNat ≤ 15 then b else a
    0 < (f - later).toNat ∧ (f - later).toNat + span ≤ 15 := by
  intro span later
  have ha := a.isLt
  have hb := b.isLt
  have hf := f.isLt
  unfold later span
  split <;> rename_i h <;> simp only [BitVec.toNat_sub] at h one two ⊢ <;> omega

theorem gb10_sve_store_span_candidates {real : Type} [SailReal real]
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
      ∀ r ∈ rows, ∀ t ∈ rows,
        let a := addr r
        let b := addr t
        let span := min (b - a).toNat (a - b).toNat
        let later := if (b - a).toNat ≤ 15 then b else a
        let candidates := (List.range' 1 (15 - span)).map fun k => BitVec.ofNat 64 k + later
        va ∈ candidates ∧ candidates.Nodup ∧ candidates.length = 15 - span := by
  intro above pos isStore rows addr
  obtain ⟨va,u,z,d,byte,_,_,call,_,near,_⟩ :=
    gb10_sve_nearest_store H matched host wb aligned view p hp hit ok above pos isStore
  refine ⟨va,u,z,d,byte,call,?_⟩
  intro r hr t ht a b span later candidates
  have lim : 0 < (va - later).toNat ∧ (va - later).toNat + span ≤ 15 :=
    gaps a b va (near r hr) (near t ht)
  have valid (k) : k ∈ List.range' 1 (15 - span) ↔ 0 < k ∧ k + span ≤ 15 := by
    rw [List.mem_range'_1]
    omega
  refine ⟨List.mem_map.mpr ⟨_,(valid _).mpr lim,?_⟩,?_,?_⟩
  · simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.sub_add_cancel]
  · apply List.pairwise_map.mpr
    have nd : (List.range' 1 (15 - span)).Nodup := List.nodup_range'
    apply nd.imp_of_mem
    intro x y hx hy ne eq
    have lx := (valid x).mp hx
    have ly := (valid y).mp hy
    have numeric := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at numeric
    have base := later.isLt
    omega
  · simp [candidates]

end IsaWitness.Chip.GB10
end
