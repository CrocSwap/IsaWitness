/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFullTraceRetires
public import IsaWitness.Chip.GB10.SveNextFault
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
open Forms.Sve
open scoped List
theorem gb10_sve_fault_page_order {real : Type} [SailReal real]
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
    rows.length ≤ 15 ∧
    ∃ va : BitVec 64, some va.toNat ∉ rows.map Prod.fst ∧
      (∀ row ∈ rows,
        let page := (BitVec.ofNat 64 (row.1.getD 0)).toNat / 4096
        va.toNat / 4096 = page ∨ va.toNat / 4096 = (page + 1) % 2 ^ 52) ∧
      ∃ drawn sF sX z u ex d, ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
          ∃ byte, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  obtain ⟨va,fresh,near,call⟩ :=
    gb10_sve_next_fault H matched host wb aligned view p hp hit ok above pos
  have bound := (gb10_sve_full_trace_retires H matched host wb aligned view p hp hit ok).1 above
  refine ⟨Nat.le_of_lt_succ bound,va,fresh,?_,call⟩
  intro row hr page
  have h := (near row hr).2
  let prev := BitVec.ofNat 64 (row.1.getD 0)
  change (va - prev).toNat ≤ 15 at h
  change va.toNat / 4096 = prev.toNat / 4096 ∨
    va.toNat / 4096 = (prev.toNat / 4096 + 1) % 2 ^ 52
  have a := prev.isLt
  have b := va.isLt
  rw [BitVec.toNat_sub] at h
  omega

end IsaWitness.Chip.GB10
end
