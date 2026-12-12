/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadNextVA
public import IsaWitness.Chip.GB10.SveByteCut
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 15000
open Forms.Sve
theorem gb10_sve_load_page_start {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor),
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      let rows := dataVATraceV3 (eventDelta s final)
      (va.toNat % 4096 = 0 → ∀ r ∈ rows,
        let prev := BitVec.ofNat 64 (r.1.getD 0)
        prev.toNat / 4096 = (va.toNat / 4096 + (2^52 - 1)) % 2^52 ∧
        4081 ≤ prev.toNat % 4096 ∧ prev.toNat % 4096 ≤ 4095 ∧
        prev.toNat % 4096 + (va - prev).toNat = 4096) := by
  intro above pos load
  obtain ⟨va,u,z,d,call,_,near⟩ :=
    gb10_sve_load_next_va H matched host wb aligned view p hp hit ok above pos load
  refine ⟨va,u,z,d,call,?_⟩
  intro rows zero r hr prev
  have dist : 0 < (va - prev).toNat ∧ (va - prev).toNat ≤ 15 := near r hr
  have x := va.isLt
  have y := prev.isLt
  rw [BitVec.toNat_sub] at dist ⊢
  omega

end IsaWitness.Chip.GB10
end
