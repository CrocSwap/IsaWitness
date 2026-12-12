/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNextFault
public import IsaWitness.Chip.GB10.SveTraceSpan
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
private theorem split_line (a b : BitVec 64) (page : a.toNat / 4096 = b.toNat / 4096)
    (different : a.toNat / 64 ≠ b.toNat / 64)
    (near : (b - a).toNat ≤ 15) :
    b.toNat / 64 = a.toNat / 64 + 1 ∧ b.toNat % 64 ≤ 14 := by
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_sub] at near
  omega

theorem gb10_sve_page_line_split {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    0 < (dataVATraceV3 (eventDelta s final)).length →
    ∃ va : BitVec 64, some va.toNat ∉ (dataVATraceV3 (eventDelta s final)).map Prod.fst ∧
      (∀ row ∈ dataVATraceV3 (eventDelta s final),
        ∀ a : Nat, row.1 = some a → a / 4096 = va.toNat / 4096 →
          a / 64 ≠ va.toNat / 64 → va.toNat / 64 = a / 64 + 1 ∧ va.toNat % 64 ≤ 14) ∧
      ∃ (drawn : __InstrEnc × BitVec 32) (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
        ReachExec s sF sX drawn w ∧
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
        (Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∨
         ∃ byte : BitVec 8, Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z) := by
  intro above positive
  obtain ⟨va,missing,near,call⟩ :=
    gb10_sve_next_fault H matched host wb aligned view p hp hit ok above positive
  refine ⟨va,missing,?_,call⟩
  intro row h
  obtain ⟨start,wr,span⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp (span.subset h)
  have bound := (near _ h).2
  let a := start + BitVec.ofInt 64 i
  change (va - BitVec.ofNat 64 a.toNat).toNat ≤ 15 at bound
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at bound
  intro addr eq page different
  change some a.toNat = some addr at eq
  have same := Option.some.inj eq
  subst addr
  exact split_line a va page different bound

end IsaWitness.Chip.GB10
end
