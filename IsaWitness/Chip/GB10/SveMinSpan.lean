/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveIndexDistance
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Leak IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 16000
open Forms.Sve
open scoped List
theorem gb10_sve_min_span {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    let rows := dataVATraceV3 (eventDelta s final)
    let addr := fun row : Option Nat × Nat × Bool => BitVec.ofNat 64 (row.1.getD 0)
    ∀ (nonempty : 0 < rows.length),
    let last := rows.length - 1
    let span := (addr rows[last] - addr rows[0]).toNat
    last ≤ span ∧ (span = last ↔
      ∀ (i : Nat) (_ : i < rows.length), (addr rows[i] - addr rows[0]).toNat = i) := by
  intro rows addr nonempty last span
  have gap := gb10_sve_index_distance H matched host wb aligned view p hp hit ok
  have endLt : last < rows.length := by unfold last; omega
  have bound : last ≤ span := by
    simpa only [Nat.sub_zero] using (gap 0 last nonempty endLt (Nat.zero_le _)).1
  refine ⟨bound,?_,fun contiguous => contiguous last endLt⟩
  intro tight i hi
  have le : i ≤ last := by unfold last; omega
  have left : i ≤ (addr rows[i] - addr rows[0]).toNat ∧
      (addr rows[i] - addr rows[0]).toNat ≤ 15 := by
    simpa only [Nat.sub_zero] using gap 0 i nonempty hi (Nat.zero_le _)
  have right : last - i ≤ (addr rows[last] - addr rows[i]).toNat ∧
      (addr rows[last] - addr rows[i]).toNat ≤ 15 := gap i last hi endLt le
  have add : (addr rows[last] - addr rows[i]) + (addr rows[i] - addr rows[0]) =
      addr rows[last] - addr rows[0] := by
    rw [BitVec.sub_eq_add_neg (addr rows[i]) (addr rows[0]),← BitVec.add_assoc,BitVec.sub_add_cancel,BitVec.sub_eq_add_neg]
  have total := congrArg BitVec.toNat add
  rw [BitVec.toNat_add] at total
  unfold span at tight
  omega

end IsaWitness.Chip.GB10
end
