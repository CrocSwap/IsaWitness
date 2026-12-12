/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreCandidates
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
theorem gb10_sve_store_candidate_agreement {real : Type} [SailReal real]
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
      let candidates := fun i (h : i < rows.length) =>
        (List.range' (rows.length - i) (16 - rows.length)).map fun k =>
          BitVec.ofNat 64 k + addr rows[i]
      ∀ base : BitVec 64,
        (∀ i (h : i < rows.length), addr rows[i] = base + BitVec.ofNat 64 i) →
        ∀ i j (hi : i < rows.length) (hj : j < rows.length),
          va ∈ candidates i hi ∧ candidates i hi = candidates j hj := by
  intro above pos isStore rows addr
  obtain ⟨va,u,z,d,byte,call,info⟩ :=
    gb10_sve_store_candidates H matched host wb aligned view p hp hit ok above pos isStore
  refine ⟨va,u,z,d,byte,call,?_⟩
  intro candidates base contiguous i j hi hj
  refine ⟨(info i hi).1,?_⟩
  apply List.ext_getElem
  · simp [candidates]
  intro k hk hl
  unfold candidates
  rw [List.getElem_map,List.getElem_map,List.getElem_range',List.getElem_range',
    contiguous i hi,contiguous j hj]
  have normalize (x : Nat) (h : x < rows.length) :
      BitVec.ofNat 64 (rows.length - x + 1 * k) + (base + BitVec.ofNat 64 x) =
        base + BitVec.ofNat 64 (rows.length + k) := by
    rw [← BitVec.add_assoc,BitVec.add_comm _ base,BitVec.add_assoc,← BitVec.ofNat_add]
    rw [show rows.length - x + 1 * k + x = rows.length + k by omega]
  exact (normalize i hi).trans (normalize j hj).symm

end IsaWitness.Chip.GB10
end
