/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFaultRange
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
theorem gb10_sve_fault_extent {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    ∀ first rest, dataVATraceV3 (eventDelta s final) = first :: rest →
    let addr := fun row : Option Nat × Nat × Bool => BitVec.ofNat 64 (row.1.getD 0)
    (∀ row ∈ first :: rest, (addr row - addr first).toNat ≤ 14) ∧
    (first :: rest).Pairwise (fun a b =>
      0 < (addr b - addr a).toNat ∧ (addr b - addr a).toNat ≤ 14) := by
  intro above first rest eq addr
  obtain ⟨va,limit,before,_⟩ :=
    gb10_sve_fault_range H matched host wb aligned view p hp hit ok above first rest eq
  have extent (row) (hr : row ∈ first :: rest) : (addr row - addr first).toNat ≤ 14 :=
    Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (before row hr) limit)
  have ordered := gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  rw [eq] at ordered
  refine ⟨extent,ordered.imp_of_mem ?_⟩
  intro a b ha hb h
  change 0 < (addr b - addr a).toNat ∧ (addr b - addr a).toNat ≤ 15 at h
  have low := extent a ha
  have high := extent b hb
  have sum : (addr b - addr a) + (addr a - addr first) = addr b - addr first := by
    rw [BitVec.sub_eq_add_neg (addr a) (addr first),← BitVec.add_assoc,
      BitVec.sub_add_cancel,BitVec.sub_eq_add_neg]
  rw [← sum,BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)] at high
  exact ⟨h.1,by omega⟩

end IsaWitness.Chip.GB10
end
