/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLoadLastDistance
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
theorem gb10_sve_load_adjacent {real : Type} [SailReal real]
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
      (rows.length = 15 →
        (va - addr last).toNat = 1 ∧ addr last + 1#64 = va ∧
        va.toNat = ((addr last).toNat + 1) % 2^64) := by
  intro above pos isLoad rows addr
  obtain ⟨va,u,z,d,pre,last,call,split,positive,bound⟩ :=
    gb10_sve_load_last_distance H matched host wb aligned view p hp hit ok above pos isLoad
  refine ⟨va,u,z,d,pre,last,call,split,?_⟩
  intro full
  change 0 < (va - addr last).toNat at positive
  change (va - addr last).toNat + rows.length ≤ 16 at bound
  have gap : (va - addr last).toNat = 1 := by omega
  have succ : va.toNat = ((addr last).toNat + 1) % 2^64 := by
    have a := va.isLt
    have b := (addr last).isLt
    rw [BitVec.toNat_sub] at gap
    omega
  refine ⟨gap,BitVec.eq_of_toNat_eq ?_,succ⟩
  rw [BitVec.toNat_add]
  exact succ.symm

end IsaWitness.Chip.GB10
end
