/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreNextVA
public import IsaWitness.Chip.GB10.SveTraceDistance
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 15000
open Forms.Sve
theorem gb10_sve_prior_page {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8),
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      some va.toNat ∉ (dataVATraceV3 (eventDelta s final)).map Prod.fst ∧
      let rows := dataVATraceV3 (eventDelta s final)
      let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
      let page := fun r => (addr r).toNat / 4096
      ∀ k, va.toNat / 4096 ∉ (rows.take k).map page →
        ∀ r ∈ rows.take k,
          page r = (va.toNat / 4096 + (2^52 - 1)) % 2^52 ∧
          4081 ≤ (addr r).toNat % 4096 ∧
          (va - addr r).toNat = 4096 - (addr r).toNat % 4096 + va.toNat % 4096 := by
  intro above pos store
  obtain ⟨va,u,z,d,byte,call,miss,near⟩ :=
    gb10_sve_store_next_va H matched host wb aligned view p hp hit ok above pos store
  refine ⟨va,u,z,d,byte,call,miss,?_⟩
  intro rows addr page k prior r hr
  have diff : page r ≠ va.toNat / 4096 := fun eq => prior (List.mem_map.mpr ⟨r,hr,eq⟩)
  have gap : (va - addr r).toNat ≤ 15 := (near r (List.mem_of_mem_take hr)).2
  have x := va.isLt
  have y := (addr r).isLt
  unfold page at diff ⊢
  rw [BitVec.toNat_sub] at gap ⊢
  omega

end IsaWitness.Chip.GB10
end
