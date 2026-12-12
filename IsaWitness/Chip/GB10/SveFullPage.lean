/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveFullStart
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
theorem gb10_sve_full_page {real : Type} [SailReal real]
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
      ((∃ va : Nat, (some va,1,wr) ∈ dataVATraceV3 (eventDelta s final) ∧
        va / 4096 ≠ start.toNat / 4096) ↔ 4080 < start.toNat % 4096) := by
  intro full
  obtain ⟨start,wr,first,tr,_⟩ := gb10_sve_full_start H matched host wb aligned view p hp hit ok full
  refine ⟨start,wr,first,?_⟩
  rw [tr]
  have bs := start.isLt
  have addr (i : Nat) (hi : i < 16) :
      (start + BitVec.ofInt 64 i).toNat = (start.toNat + i) % 2^64 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofInt,
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show i < 2^64 by omega))]
    rfl
  constructor
  · rintro ⟨va,mem,other⟩
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp mem
    have lt : i < 16 := by simpa using hi
    have e := Option.some.inj (Prod.mk.inj eq).1
    rw [addr i lt] at e
    omega
  intro high
  refine ⟨(start + BitVec.ofInt 64 (15 : Nat)).toNat,List.mem_map.mpr ⟨15,by decide,rfl⟩,?_⟩
  rw [addr 15 (by decide)]
  omega

end IsaWitness.Chip.GB10
end
