/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultCount
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_fault_offset_page {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    ∀ first rest, dataVATraceV3 (eventDelta s final) = first :: rest →
      let addr := fun row : Option Nat × Nat × Bool => BitVec.ofNat 64 (row.1.getD 0)
      let start := (addr first).toNat
      let count := (first :: rest).length
      ∃ va : BitVec 64,
        ((va.toNat / 4096 = start / 4096 ∧
          start % 4096 + count ≤ va.toNat % 4096 ∧ va.toNat % 4096 ≤ start % 4096 + 15) ∨
         (va.toNat / 4096 = (start / 4096 + 1) % 2 ^ 52 ∧
          start % 4096 + count ≤ 4096 + va.toNat % 4096 ∧
          4096 + va.toNat % 4096 ≤ start % 4096 + 15)) ∧
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above first rest eq addr start count
  obtain ⟨va,lo,hi,_,call⟩ :=
    gb10_sve_fault_count H matched host wb aligned view p hp hit ok above first rest eq
  refine ⟨va,?_,call⟩
  change count ≤ (va - addr first).toNat at lo
  change (va - addr first).toNat ≤ 15 at hi
  have a := (addr first).isLt
  have b := va.isLt
  rw [BitVec.toNat_sub] at lo hi
  unfold start
  by_cases same : va.toNat / 4096 = (addr first).toNat / 4096
  · left; omega
  · right; omega

end IsaWitness.Chip.GB10
end
