/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStoreNextVA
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
theorem gb10_sve_store_span_recover {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = st1bBrKey ∨ p.key = st1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8),
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      ∀ r ∈ rows, ∀ t ∈ rows, (addr t - addr r).toNat = 14 →
        (va - addr r).toNat = 15 ∧ (va - addr t).toNat = 1 ∧
        va = addr r + 15#64 ∧ va = addr t + 1#64 := by
  intro above pos store rows addr
  obtain ⟨va,u,z,d,byte,call,_,near⟩ :=
    gb10_sve_store_next_va H matched host wb aligned view p hp hit ok above pos store
  refine ⟨va,u,z,d,byte,call,?_⟩
  intro r hr t ht span
  have a : 0 < (va - addr r).toNat ∧ (va - addr r).toNat ≤ 15 := near r hr
  have b : 0 < (va - addr t).toNat ∧ (va - addr t).toNat ≤ 15 := near t ht
  have x := (addr r).isLt
  have y := (addr t).isLt
  have wlim := va.isLt
  simp only [BitVec.toNat_sub] at a b span ⊢
  refine ⟨by omega,by omega,BitVec.eq_of_toNat_eq ?_,BitVec.eq_of_toNat_eq ?_⟩
  · rw [BitVec.toNat_add]
    change va.toNat = ((addr r).toNat + 15) % 2^64
    omega
  · rw [BitVec.toNat_add]
    change va.toNat = ((addr t).toNat + 1) % 2^64
    omega

end IsaWitness.Chip.GB10
end
