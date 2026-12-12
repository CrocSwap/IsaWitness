/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNearestLoad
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
theorem gb10_sve_load_adjacent_cut {real : Type} [SailReal real]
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
      ∀ n < rows.length, ∀ r ∈ rows.take n, 1 < (va - addr r).toNat := by
  intro above pos load rows addr
  obtain ⟨va,u,z,d,pre,last,call,split,near,closest⟩ :=
    gb10_sve_nearest_load H matched host wb aligned view p hp hit ok above pos load
  refine ⟨va,u,z,d,pre,last,call,split,?_⟩
  intro n lt r mem
  have decomp : rows = pre ++ [last] := split
  have len : n ≤ pre.length := by simp [decomp] at lt; omega
  rw [decomp, List.take_append_of_le_length len] at mem
  have positive : 0 < (va - addr last).toNat :=
    (near last (show last ∈ rows by simp [decomp])).1
  exact Nat.lt_of_le_of_lt positive (closest r (List.mem_of_mem_take mem))

end IsaWitness.Chip.GB10
end
