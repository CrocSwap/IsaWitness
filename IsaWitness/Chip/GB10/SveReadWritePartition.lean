/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveNoReadAfterWrite
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Leak
set_option maxHeartbeats 1000000

theorem gb10_sve_read_write_partition {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    ∀ pre : List (Option Nat × Nat × Bool), pre <+: dataVATraceV3 (eventDelta s final) →
      pre = (pre.filter fun row => !row.2.2) ++ (pre.filter fun row => row.2.2) ∧
      ((pre.filter fun row => !row.2.2) = [] ∨ (pre.filter fun row => row.2.2) = []) := by
  intro pre hpre
  have uniform := (gb10_sve_no_read_after_write H matched host wb aligned view p hp hit ok).1
  by_cases empty : pre = []
  · simp [empty]
  obtain ⟨row,mem⟩ := List.exists_mem_of_ne_nil _ empty
  have hAll (r : Option Nat × Nat × Bool) (hr : r ∈ pre) := uniform r (hpre.subset hr) row (hpre.subset mem)
  have hRead : (pre.filter fun r => !r.2.2) = pre.filter (fun _ => !row.2.2) :=
    List.filter_congr fun r hr => by rw [hAll r hr]
  have hWrite : (pre.filter fun r => r.2.2) = pre.filter (fun _ => row.2.2) :=
    List.filter_congr hAll
  rw [hRead,hWrite]
  have on : pre.filter (fun _ => true) = pre := List.filter_eq_self.mpr (fun _ _ => rfl)
  have off : pre.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (fun _ _ => by decide)
  cases row.2.2 <;> simp [on,off]

end IsaWitness.Chip.GB10
end
