/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNearestStore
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
theorem gb10_sve_adjacent_line {real : Type} [SailReal real]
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
      ((va - addr last).toNat = 1 →
        ((addr last).toNat / 64 ≠ va.toNat / 64 ↔ va.toNat % 64 = 0) ∧
        ((addr last).toNat % 64 = 63 ↔ va.toNat % 64 = 0) ∧
        ((∀ r ∈ rows, (addr r).toNat / 64 ≠ va.toNat / 64) ↔ va.toNat % 64 = 0)) := by
  intro above pos store rows addr
  obtain ⟨va,u,z,d,byte,pre,last,call,decomp,near,_⟩ :=
    gb10_sve_nearest_store H matched host wb aligned view p hp hit ok above pos store
  change rows = pre ++ [last] at decomp
  refine ⟨va,u,z,d,byte,pre,last,call,decomp,?_⟩
  intro gap
  have bv := va.isLt
  have bl := (addr last).isLt
  rw [BitVec.toNat_sub] at gap
  have transition : (addr last).toNat / 64 ≠ va.toNat / 64 ↔ va.toNat % 64 = 0 := by omega
  refine ⟨transition,by omega,?_⟩
  constructor
  · exact fun allRows => transition.mp (allRows last (by rw [decomp]; simp))
  intro zero r mem
  have h : 0 < (va - addr r).toNat ∧ (va - addr r).toNat ≤ 15 := near r mem
  simp only [BitVec.toNat_sub] at h
  have br := (addr r).isLt
  omega

end IsaWitness.Chip.GB10
end
