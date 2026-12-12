/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultCandidates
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
theorem gb10_sve_candidate_page {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    ∀ first rest, dataVATraceV3 (eventDelta s final) = first :: rest →
      let start := BitVec.ofNat 64 (first.1.getD 0)
      let k := (first :: rest).length
      let candidates := (List.range' k (16 - k)).map (fun i => start + BitVec.ofNat 64 i)
      let page := (start + BitVec.ofNat 64 k).toNat / 4096
      ((∀ v ∈ candidates, v.toNat / 4096 = page) ↔
        (start + 15#64).toNat / 4096 = page) ∧
      ∃ va ∈ candidates, ((∀ v ∈ candidates, v.toNat / 4096 = page) → va.toNat / 4096 = page) ∧
      ∃ drawn sF sX z u ex d, ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
          ∃ byte, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above first rest eq start k candidates page
  obtain ⟨_,va,mem,call⟩ :=
    gb10_sve_fault_candidates H matched host wb aligned view p hp hit ok above first rest eq
  refine ⟨?_,va,mem,fun allOn => allOn _ mem,call⟩
  have bound : k ≤ 15 := by
    obtain ⟨i,hi,_⟩ := List.mem_map.mp mem
    obtain ⟨j,hj,_⟩ := List.mem_range'.mp hi
    omega
  constructor
  · intro h
    exact h _ (List.mem_map.mpr ⟨15,List.mem_range'.mpr ⟨15-k,by omega,by omega⟩,rfl⟩)
  · intro last v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    obtain ⟨j,hj,idx⟩ := List.mem_range'.mp hi
    have size := start.isLt
    unfold page at last ⊢
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at last ⊢
    omega

end IsaWitness.Chip.GB10
end
