/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNearestLoad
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
theorem gb10_sve_load_touched {real : Type} [SailReal real]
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
      let gap := (va - addr last).toNat
      ((∃ r ∈ rows, (addr r).toNat / 4096 = va.toNat / 4096) ↔ gap ≤ va.toNat % 4096) ∧
      ((addr last).toNat / 4096 = va.toNat / 4096 ↔ gap ≤ va.toNat % 4096) := by
  intro above pos load rows addr
  obtain ⟨va,u,z,d,pre,last,call,split,near,closest⟩ :=
    gb10_sve_nearest_load H matched host wb aligned view p hp hit ok above pos load
  refine ⟨va,u,z,d,pre,last,call,split,?_⟩
  intro gap
  change rows = pre ++ [last] at split
  have lastMem : last ∈ rows := by rw [split]; simp
  have classify (r) (mem : r ∈ rows) :
      (addr r).toNat / 4096 = va.toNat / 4096 ↔ (va - addr r).toNat ≤ va.toNat % 4096 := by
    have small : (va - addr r).toNat ≤ 15 := (near r mem).2
    have x := (addr r).isLt
    have y := va.isLt
    rw [BitVec.toNat_sub] at small ⊢
    omega
  refine ⟨⟨?_,fun h => ⟨last,lastMem,(classify last lastMem).mpr h⟩⟩,classify last lastMem⟩
  rintro ⟨r,hr,same⟩
  have le := (classify r hr).mp same
  rw [split] at hr
  rcases List.mem_append.mp hr with h | h
  · exact Nat.le_trans (Nat.le_of_lt (closest r h)) le
  · rw [List.mem_singleton.mp h] at le
    exact le

end IsaWitness.Chip.GB10
end
