/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveTraceSpan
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
theorem gb10_sve_trace_distance {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    (dataVATraceV3 (eventDelta s final)).Pairwise (fun a b =>
      let d := (BitVec.ofNat 64 (b.1.getD 0) - BitVec.ofNat 64 (a.1.getD 0)).toNat
      0 < d ∧ d ≤ 15) := by
  obtain ⟨start,wr,sub⟩ := gb10_sve_trace_span H matched host wb aligned view p hp hit ok
  apply List.Pairwise.sublist sub
  apply List.pairwise_map.mpr
  have increasing : (List.range' 0 16).Pairwise (· < ·) := List.pairwise_lt_range' 1
  refine increasing.imp_of_mem ?_
  intro i j _ hj lt
  have bound : j < 16 := by simpa using hj
  have eq : (j : Int) = i + ((j - i : Nat) : Int) := by omega
  have small : (BitVec.ofInt 64 (j - i : Nat)).toNat = j - i := by
    rw [BitVec.toNat_ofInt,Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show j - i < 2 ^ 64 by omega))]
    rfl
  have diff : (BitVec.ofNat 64 (start + BitVec.ofInt 64 j).toNat -
      BitVec.ofNat 64 (start + BitVec.ofInt 64 i).toNat).toNat = j - i := by
    rw [BitVec.ofNat_toNat,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.setWidth_eq,
      eq,BitVec.ofInt_add,← BitVec.add_assoc,BitVec.add_comm _ (BitVec.ofInt 64 (j - i : Nat)),
      BitVec.add_sub_cancel,small]
  dsimp only [Option.getD]
  rw [diff]
  omega

end IsaWitness.Chip.GB10
end
