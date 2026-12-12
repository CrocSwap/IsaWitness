/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiObservedLane
public import IsaWitness.Chip.GB10.SveGb10Length
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Bytes.Base
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false


open SimdLength Forms.Sve Forms.Sve.Ld1bBi Forms.Sve.Bytes
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

open IsaWitness.Std.Leak Ld1bRegistry
theorem gb10_ld1bBi_unique_lane {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final) :
    ∀ x : Fields, encode x = w →
    let n := predicateSize (lengthAt s.regs).toNat
    let m := pValue (pg x) n s.regs
    let addr := address x.imm4.toInt n (Bytes.base x.rn s.regs)
    ∀ row ∈ dataVATraceV3 (eventDelta s final), ∃ i : Nat, i < n ∧ Mask.active m 8 i = true ∧
      row = (some (addr i).toNat,1,false) ∧
      ∀ j : Nat, j < n → row.1 = some (addr j).toNat → j = i := by
  intro x word n m addr row hrow
  obtain ⟨i,hi,active,rfl⟩ :=
    gb10_ld1bBi_observed_lane H matched aligned view host wb hit ok x word row hrow
  refine ⟨i,hi,active,rfl,?_⟩
  intro j hj same
  have eq : (addr i).toNat = (addr j).toNat := Option.some.inj same
  have bound : n ≤ 16 := by unfold n; rw [gb10_sve_length matched]; decide
  have cancel (b : BitVec 64) (k : Int)
      (h : (Sail.BitVec.addInt b ((k + i) * 1)).toNat =
        (Sail.BitVec.addInt b ((k + j) * 1)).toNat) : j = i := by
    have small (x : Nat) (hx : x < n) : (BitVec.ofInt 64 x).toNat = x := by
      rw [BitVec.toNat_ofInt,Int.emod_eq_of_lt (by omega) (by exact_mod_cast (show x < 2 ^ 64 by omega))]
      rfl
    simp only [Int.mul_one,Sail.BitVec.addInt,BitVec.ofInt_add,← BitVec.add_assoc,
      BitVec.toNat_add,small i hi,small j hj] at h
    omega
  exact cancel (Bytes.base x.rn s.regs) (x.imm4.toInt * n) eq

end IsaWitness.Chip.GB10
end
