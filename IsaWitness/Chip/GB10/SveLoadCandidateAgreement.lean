/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadCandidates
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
theorem gb10_sve_load_candidate_agreement {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      ∀ base : BitVec 64,
        (∀ i (h : i < rows.length), addr rows[i] = base + BitVec.ofNat 64 i) →
        let common := (List.range' rows.length (16 - rows.length)).map fun j => base + BitVec.ofNat 64 j
        ∀ i (h : i < rows.length),
          let offsets := List.range' (rows.length - i) (16 - rows.length)
          let candidates := offsets.map fun j => addr rows[i] + BitVec.ofNat 64 j
          candidates = common ∧ va ∈ common ∧ common.Nodup ∧ common.length = 16 - rows.length := by
  intro above pos load rows addr
  obtain ⟨va,u,z,d,call,indices⟩ :=
    gb10_sve_load_candidates H matched host wb aligned view p hp hit ok above pos load
  refine ⟨va,u,z,d,call,?_⟩
  intro base contiguous common i hi offsets candidates
  have eq : candidates = common := by
    unfold candidates offsets common
    apply List.ext_getElem (by simp)
    intro j hj hk
    simp only [List.getElem_map,List.getElem_range',Nat.one_mul,contiguous]
    rw [BitVec.add_assoc,← BitVec.ofNat_add,show i + (rows.length - i + j) = rows.length + j by omega]
  obtain ⟨mem,nd,len,_⟩ := indices i hi
  exact ⟨eq,by rw [← eq]; exact ⟨mem,nd,len⟩⟩

end IsaWitness.Chip.GB10
end
