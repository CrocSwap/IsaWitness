/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultAfter
public import IsaWitness.Chip.GB10.SveIndexDistance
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
theorem gb10_sve_candidate_suffix {real : Type} [SailReal real]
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
      let last := (first :: rest)[rest.length]
      let j := (BitVec.ofNat 64 (last.1.getD 0) - start).toNat
      let narrowed := (List.range' (j+1) (15-j)).map fun i => start + BitVec.ofNat 64 i
      narrowed <:+ candidates ∧ narrowed = candidates.drop (j+1-k) ∧
      ∃ va ∈ narrowed,
      ∃ drawn sF sX z u ex d, ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
          ∃ byte, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above first rest eq start k candidates last j narrowed
  have idx := gb10_sve_index_distance H matched host wb aligned view p hp hit ok
  rw [eq] at idx
  have lo : rest.length ≤ j := (idx 0 rest.length (by simp) (by simp) (Nat.zero_le _)).1
  obtain ⟨hi,_,fault⟩ := gb10_sve_fault_after H matched host wb aligned view p hp hit ok above
    first rest eq last (List.getElem_mem ..)
  change j ≤ 14 at hi
  have size : k = rest.length + 1 := rfl
  let extra := (List.range' k (j+1-k)).map fun i => start + BitVec.ofNat 64 i
  have split : extra ++ narrowed = candidates := by
    unfold extra narrowed candidates
    rw [← List.map_append]
    have h := List.range'_append_1 (s := k) (m := j+1-k) (n := 15-j)
    rw [show k + (j+1-k) = j+1 by omega,show j+1-k+(15-j) = 16-k by omega] at h
    rw [h]
  refine ⟨⟨extra,split⟩,?_,fault⟩
  have len : extra.length = j+1-k := by simp [extra]
  rw [← split,← len,List.drop_left]

end IsaWitness.Chip.GB10
end
