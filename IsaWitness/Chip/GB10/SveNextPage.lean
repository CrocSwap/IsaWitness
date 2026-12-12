/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultPageCount
public import IsaWitness.Chip.GB10.SveNextFault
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
private theorem sve_next_page_of_distance (first fault : BitVec 64)
    (near : 0 < (fault - first).toNat ∧ (fault - first).toNat ≤ 15)
    (cross : fault.toNat / 4096 ≠ first.toNat / 4096) :
    4080 < first.toNat % 4096 ∧
    fault.toNat / 4096 = (first.toNat / 4096 + 1) % 2^52 ∧
    (fault - first).toNat = 4096 - first.toNat % 4096 + fault.toNat % 4096 := by
  rw [BitVec.toNat_sub] at near ⊢
  have a := first.isLt
  have b := fault.isLt
  omega

theorem gb10_sve_next_page {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    ∀ (head : Option Nat × Nat × Bool) tail, dataVATraceV3 (eventDelta s final) = head :: tail →
    let first := BitVec.ofNat 64 (head.1.getD 0)
    let rows := dataVATraceV3 (eventDelta s final)
    ∃ va : BitVec 64, some va.toNat ∉ rows.map Prod.fst ∧
      (va.toNat / 4096 ≠ first.toNat / 4096 →
        4080 < first.toNat % 4096 ∧
        va.toNat / 4096 = (first.toNat / 4096 + 1) % 2^52 ∧
        rows.length ≤ 4096 - first.toNat % 4096 + va.toNat % 4096) ∧
      (rows.filter fun row => row.1.getD 0 / 4096 == head.1.getD 0 / 4096).length ≤
        4096 - head.1.getD 0 % 4096 ∧
      ((∀ row ∈ rows, row.1.getD 0 / 4096 = head.1.getD 0 / 4096) →
        rows.length ≤ 4096 - head.1.getD 0 % 4096) ∧
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above head tail eq first rows
  obtain ⟨va,missing,near,call⟩ :=
    gb10_sve_next_fault H matched host wb aligned view p hp hit ok above (by simp [eq])
  obtain ⟨limit,filtered,total⟩ :=
    gb10_sve_fault_page_count H matched host wb aligned view p hp hit ok eq va near
  refine ⟨va,missing,?_,filtered,total,call⟩
  intro cross
  obtain ⟨offset,page,dist⟩ := sve_next_page_of_distance first va
    (near head (by rw [eq]; exact List.mem_cons_self)) cross
  exact ⟨offset,page,Nat.le_trans limit (Nat.le_of_eq dist)⟩

end IsaWitness.Chip.GB10
end
