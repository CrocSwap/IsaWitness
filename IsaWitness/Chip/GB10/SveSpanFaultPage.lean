/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveSpanFaultPair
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
theorem gb10_sve_span_fault_page {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    ∀ first rest, dataVATraceV3 (eventDelta s final) = first :: rest →
      ∀ row ∈ first :: rest,
      let start := BitVec.ofNat 64 (first.1.getD 0)
      (BitVec.ofNat 64 (row.1.getD 0) - start).toNat = 14 →
      4080 < start.toNat % 4096 →
      (start + 15#64).toNat / 4096 = (start.toNat / 4096 + 1) % (2^52) ∧
      (start + 15#64).toNat / 4096 ≠ start.toNat / 4096 ∧
      (start + 15#64).toNat % 4096 = start.toNat % 4096 - 4081 ∧
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read (start + 15#64) 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set (start + 15#64) 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above first rest eq row h start dist high
  obtain ⟨va,ha,_,call,_⟩ := gb10_sve_span_fault_pair H matched host wb aligned view p hp hit ok
    H matched host wb aligned view p hp hit ok above above first rest first rest eq eq rfl
    ⟨row,h,dist⟩ ⟨row,h,dist⟩
  rw [ha] at call
  have page (a : BitVec 64) (gt : 4080 < a.toNat % 4096) :
      (a + 15#64).toNat / 4096 = (a.toNat / 4096 + 1) % (2^52) ∧
      (a + 15#64).toNat / 4096 ≠ a.toNat / 4096 ∧
      (a + 15#64).toNat % 4096 = a.toNat % 4096 - 4081 := by
    have small := a.isLt
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  obtain ⟨pg,ne,off⟩ := page start high
  exact ⟨pg,ne,off,call⟩

end IsaWitness.Chip.GB10
end
