/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFifteenFault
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
theorem gb10_sve_fifteen_missing {real : Type} [SailReal real]
    {w : BitVec 32} {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (p : Pattern model) (hp : p ∈ patterns)
    (hit : w &&& p.descriptor.mask = p.descriptor.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    final.regs.PSTATE.EL ≠ EL0 →
    (dataVATraceV3 (eventDelta s final)).length = 15 →
    ∃ (start : BitVec 64) (wr : Bool),
      (dataVATraceV3 (eventDelta s final)).head? = some (some start.toNat,1,wr) ∧
      dataVATraceV3 (eventDelta s final) =
        (List.range' 0 15).map (fun i : Nat => (some (start + BitVec.ofInt 64 i).toNat,1,wr)) ∧
      some (start + 15#64).toNat ∉ (dataVATraceV3 (eventDelta s final)).map Prod.fst := by
  intro above count
  obtain ⟨start,wr,tr⟩ := gb10_sve_fifteen_fault H matched host wb aligned view p hp hit ok above count
  refine ⟨start,wr,?_,tr,?_⟩
  · rw [tr,List.range'_succ,List.map_cons,List.head?_cons]
    change some (some (start + 0#64).toNat,1,wr) = _
    rw [BitVec.add_zero]
  rw [tr,List.map_map]
  intro mem
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp mem
  have lt : i < 15 := by simpa using hi
  have e : (start + BitVec.ofInt 64 i).toNat = (start + 15#64).toNat := Option.some.inj eq
  have small : (BitVec.ofInt 64 i).toNat = i := by
    rw [BitVec.toNat_ofInt,Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show i < 2^64 by omega))]
    rfl
  rw [BitVec.toNat_add,BitVec.toNat_add,small,BitVec.toNat_ofNat] at e
  omega

end IsaWitness.Chip.GB10
end
