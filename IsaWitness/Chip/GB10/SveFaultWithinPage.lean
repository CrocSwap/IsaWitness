/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNextFault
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
theorem gb10_sve_fault_within_page {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    ∀ (start : BitVec 64) (dir : Bool),
      (dataVATraceV3 (eventDelta s final)).head? = some (some start.toNat,1,dir) →
      start.toNat % 4096 ≤ 4080 →
    ∃ va : BitVec 64, some va.toNat ∉ (dataVATraceV3 (eventDelta s final)).map Prod.fst ∧
      start.toNat < va.toNat ∧ va.toNat ≤ start.toNat + 15 ∧
      va.toNat / 4096 = start.toNat / 4096 ∧
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above start dir head safe
  have mem : (some start.toNat,1,dir) ∈ dataVATraceV3 (eventDelta s final) := by
    cases e : dataVATraceV3 (eventDelta s final) with
    | nil => simp [e] at head
    | cons a rest =>
      rw [e,List.head?_cons] at head
      cases Option.some.inj head
      exact List.mem_cons_self ..
  obtain ⟨va,missing,distance,call⟩ :=
    gb10_sve_next_fault H matched host wb aligned view p hp hit ok above (List.length_pos_of_mem mem)
  have step := distance _ mem
  dsimp only [Option.getD] at step
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.toNat_sub] at step
  have lo := start.isLt
  have hi := va.isLt
  exact ⟨va,missing,by omega,by omega,by omega,call⟩

end IsaWitness.Chip.GB10
end
