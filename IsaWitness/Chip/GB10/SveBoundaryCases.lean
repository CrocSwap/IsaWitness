/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLastDistance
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
theorem gb10_sve_boundary_cases {real : Type} [SailReal real]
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
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor) (byte : BitVec 8), ∃ pre last,
      Mem_set va 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z ∧
      rows = pre ++ [last] ∧
      let delta := (va - addr last).toNat
      let sameLine := (addr last).toNat / 64 = va.toNat / 64
      let samePage := (addr last).toNat / 4096 = va.toNat / 4096
      (sameLine ∧ samePage ↔ delta ≤ va.toNat % 64) ∧
      (¬sameLine ∧ samePage ↔ va.toNat % 64 < delta ∧ delta ≤ va.toNat % 4096) ∧
      (¬sameLine ∧ ¬samePage ↔ va.toNat % 4096 < delta) ∧
      (sameLine → samePage) := by
  intro above pos store rows addr
  obtain ⟨va,u,z,d,byte,pre,last,call,split,_,bound⟩ :=
    gb10_sve_last_distance H matched host wb aligned view p hp hit ok above pos store
  refine ⟨va,u,z,d,byte,pre,last,call,split,?_⟩
  intro delta sameLine samePage
  change (va - addr last).toNat + rows.length ≤ 16 at bound
  have line : sameLine ↔ delta ≤ va.toNat % 64 := by
    unfold sameLine delta
    rw [BitVec.toNat_sub] at bound ⊢
    omega
  have page : samePage ↔ delta ≤ va.toNat % 4096 := by
    unfold samePage delta
    rw [BitVec.toNat_sub] at bound ⊢
    omega
  rw [line,page]
  omega

end IsaWitness.Chip.GB10
end
