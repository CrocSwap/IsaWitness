/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLastCall
public import IsaWitness.Chip.GB10.SvePageTail
public import IsaWitness.Chip.GB10.SvePageOrder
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
theorem gb10_sve_last_only_cross {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    (dataVATraceV3 (eventDelta s final)).length = 15 →
    ∃ (start : BitVec 64) (wr : Bool),
      (dataVATraceV3 (eventDelta s final)).head? = some (some start.toNat,1,wr) ∧
      ((∀ row ∈ dataVATraceV3 (eventDelta s final), row.1.getD 0 / 4096 = start.toNat / 4096) →
        ((start + 15#64).toNat / 4096 ≠ start.toNat / 4096 ↔ start.toNat % 4096 = 4081)) ∧
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read (start + 15#64) 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set (start + 15#64) 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above count
  obtain ⟨start,wr,head,call⟩ := gb10_sve_last_call H matched host wb aligned view p hp hit ok above count
  refine ⟨start,wr,head,?_,call⟩
  intro same
  obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp head
  have bound := gb10_sve_page_tail H matched host wb aligned view p hp hit ok eq
  change ((dataVATraceV3 (eventDelta s final)).filter fun row =>
    row.1.getD 0 / 4096 == start.toNat / 4096).length ≤ 4096 - start.toNat % 4096 at bound
  rw [List.filter_eq_self.mpr (fun row mem => beq_iff_eq.mpr (same row mem)),count] at bound
  have limit := start.isLt
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

end IsaWitness.Chip.GB10
end
