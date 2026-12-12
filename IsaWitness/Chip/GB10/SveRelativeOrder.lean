/- SPDX-License-Identifier: Apache-2.0 -/
module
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
theorem gb10_sve_relative_order {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    ∀ first rest, dataVATraceV3 (eventDelta s final) = first :: rest →
      let addr := fun row : Option Nat × Nat × Bool => BitVec.ofNat 64 (row.1.getD 0)
      let distance := fun row => (addr row - addr first).toNat
      (∀ row ∈ rest, 0 < distance row ∧ distance row ≤ 15) ∧
      (rest.map distance).Pairwise (· < ·) := by
  intro first rest eq
  have pair := gb10_sve_trace_distance H matched host wb aligned view p hp hit ok
  rw [eq,List.pairwise_cons] at pair
  refine ⟨pair.1,List.pairwise_map.mpr (pair.2.imp_of_mem ?_)⟩
  intro a b ha hb ab
  have increasing (x y z : BitVec 64)
      (xy : (y - x).toNat ≤ 15) (yz : 0 < (z - y).toNat ∧ (z - y).toNat ≤ 15) :
      (y - x).toNat < (z - x).toNat := by
    have chain : (z - y) + (y - x) = z - x := by
      rw [BitVec.sub_eq_add_neg y x,← BitVec.add_assoc,BitVec.sub_add_cancel,BitVec.sub_eq_add_neg]
    rw [← chain,BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
    omega
  exact increasing _ _ _ (pair.1 a ha).2 ab

end IsaWitness.Chip.GB10
end
