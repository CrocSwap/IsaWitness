/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLastDistance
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
theorem gb10_sve_sparse_cross {real : Type} [SailReal real]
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
      let gap := (va - addr last).toNat
      rows.length ≤ 16 - gap ∧
      ((addr last).toNat / 4096 ≠ va.toNat / 4096 →
        va.toNat % 4096 < gap ∧
        (∀ g : Nat, g ≤ gap → rows.length ≤ 16 - g) ∧
        rows.length ≤ 15 - va.toNat % 4096 ∧
        (rows.length = 16 - gap ↔ gap + rows.length = 16)) := by
  intro above pos store rows addr
  obtain ⟨va,u,z,d,byte,pre,last,call,split,positive,limit⟩ :=
    gb10_sve_last_distance H matched host wb aligned view p hp hit ok above pos store
  refine ⟨va,u,z,d,byte,pre,last,call,split,?_⟩
  intro gap
  change 0 < gap at positive
  change gap + rows.length ≤ 16 at limit
  change 0 < rows.length at pos
  refine ⟨by omega,?_⟩
  intro crossing
  have offset : va.toNat % 4096 < gap := by
    have bound : gap ≤ 15 := by omega
    have a := va.isLt
    have b := (addr last).isLt
    unfold gap at bound ⊢
    rw [BitVec.toNat_sub] at bound ⊢
    omega
  exact ⟨offset,by omega,by omega,by omega⟩

end IsaWitness.Chip.GB10
end
