/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLastPageHit
public import IsaWitness.Chip.GB10.SveTraceDistance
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
theorem gb10_sve_last_page_miss {real : Type} [SailReal real]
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
      ((addr last).toNat / 4096 = (va.toNat / 4096 + (2^52 - 1)) % 2^52 →
        (∀ r ∈ rows, (addr r).toNat / 4096 ≠ va.toNat / 4096) ∧
        ∀ k, va.toNat / 4096 ∉ (rows.take k).map (fun r => (addr r).toNat / 4096)) := by
  intro above pos store rows addr
  obtain ⟨va,u,z,d,byte,pre,last,call,decomp,hitPage⟩ :=
    gb10_sve_last_page_hit H matched host wb aligned view p hp hit ok above pos store
  refine ⟨va,u,z,d,byte,pre,last,call,decomp,?_⟩
  intro prev
  have miss (r) (mem : r ∈ rows) : (addr r).toNat / 4096 ≠ va.toNat / 4096 := by
    intro eq
    have same : (addr last).toNat / 4096 = va.toNat / 4096 := hitPage.mpr ⟨r,mem,eq⟩
    have h := va.isLt
    omega
  refine ⟨miss,?_⟩
  intro k mem
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
  exact miss r (List.mem_of_mem_take hr) eq

end IsaWitness.Chip.GB10
end
