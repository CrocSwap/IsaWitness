/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceSpan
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
theorem gb10_sve_fault_zero {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (above : final.regs.PSTATE.EL ≠ EL0)
    (pos : 0 < (dataVATraceV3 (eventDelta s final)).length) :
    let rows := dataVATraceV3 (eventDelta s final)
    ∃ va : BitVec 64, some va.toNat ∉ rows.map Prod.fst ∧
      (va = 0#64 → ∀ row ∈ rows, ∃ addr : Nat, row.1 = some addr ∧
        2 ^ 64 - 15 ≤ addr ∧ addr < 2 ^ 64) ∧
      ∃ drawn sF sX z u ex d, ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
          ∃ byte, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  obtain ⟨va,fresh,near,failed⟩ := gb10_sve_next_fault H matched host wb aligned view p hp hit ok above pos
  refine ⟨va,fresh,?_,failed⟩
  intro zero row h
  have dist := near row h
  obtain ⟨start,wr,span⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (span.subset h)
  let addr := start + BitVec.ofInt 64 i
  refine ⟨addr.toNat,rfl,?_,addr.isLt⟩
  change 0 < (va - BitVec.ofNat 64 addr.toNat).toNat ∧ (va - BitVec.ofNat 64 addr.toNat).toNat ≤ 15 at dist
  rw [zero,BitVec.ofNat_toNat,BitVec.setWidth_eq] at dist
  have eq := congrArg BitVec.toNat (BitVec.sub_add_cancel (0#64) addr)
  rw [BitVec.toNat_add] at eq
  change ((0#64 - addr).toNat + addr.toNat) % 2 ^ 64 = 0 at eq
  omega

end IsaWitness.Chip.GB10
end
