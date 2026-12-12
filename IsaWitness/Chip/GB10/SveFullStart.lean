/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFullAddresses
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
theorem gb10_sve_full_start {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    (dataVATraceV3 (eventDelta s final)).length = 16 →
    ∃ (start : BitVec 64) (wr : Bool),
      (dataVATraceV3 (eventDelta s final)).head? = some (some start.toNat,1,wr) ∧
      dataVATraceV3 (eventDelta s final) =
        (List.range' 0 16).map (fun i : Nat => (some (start + BitVec.ofInt 64 i).toNat,1,wr)) ∧
      ∀ (other : BitVec 64) (dir : Bool),
        (dataVATraceV3 (eventDelta s final)).head? = some (some other.toNat,1,dir) →
        other = start ∧ dir = wr := by
  intro full
  obtain ⟨start,wr,tr⟩ := gb10_sve_full_addresses H matched host wb aligned view p hp hit ok full
  have first : (dataVATraceV3 (eventDelta s final)).head? = some (some start.toNat,1,wr) := by
    rw [tr,List.range'_succ,List.map_cons,List.head?_cons]
    change some (some (start + 0#64).toNat,1,wr) = _
    rw [BitVec.add_zero]
  refine ⟨start,wr,first,tr,?_⟩
  intro other dir eq
  rw [first] at eq
  have pair := Prod.mk.inj (Option.some.inj eq)
  exact ⟨BitVec.eq_of_toNat_eq (Option.some.inj pair.1).symm,(Prod.mk.inj pair.2).2.symm⟩

end IsaWitness.Chip.GB10
end
