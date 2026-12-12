/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadTouched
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
theorem gb10_sve_load_line_absent {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 → 0 < (dataVATraceV3 (eventDelta s final)).length →
    (p.key = ld1bBrKey ∨ p.key = ld1bBiKey) →
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := fun r : Option Nat × Nat × Bool => BitVec.ofNat 64 (r.1.getD 0)
    ∃ (va : BitVec 64) (u z : State) (d : AccessDescriptor), ∃ pre last,
      Mem_read va 1 d u = .error (.User (.Error_ExceptionTaken ())) z ∧
      rows = pre ++ [last] ∧
      ((addr last).toNat / 4096 ≠ va.toNat / 4096 →
        (∀ r ∈ rows, (addr r).toNat / 64 ≠ va.toNat / 64) ∧
        ∀ k, va.toNat / 64 ∉ (rows.take k).map (fun r => (addr r).toNat / 64)) := by
  intro above pos load rows addr
  obtain ⟨va,u,z,d,pre,last,call,split,touched,lastPage⟩ :=
    gb10_sve_load_touched H matched host wb aligned view p hp hit ok above pos load
  refine ⟨va,u,z,d,pre,last,call,split,?_⟩
  intro crossed
  have miss (r) (hr : r ∈ rows) : (addr r).toNat / 64 ≠ va.toNat / 64 := by
    intro line
    have same : (addr r).toNat / 4096 = va.toNat / 4096 := by omega
    exact crossed (lastPage.mpr (touched.mp ⟨r,hr,same⟩))
  refine ⟨miss,?_⟩
  intro k mem
  obtain ⟨r,hr,e⟩ := List.mem_map.mp mem
  exact miss r (List.mem_of_mem_take hr) e

end IsaWitness.Chip.GB10
end
