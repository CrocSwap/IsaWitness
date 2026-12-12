/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Std.Forms.Sve.St1bBi.Access
public import IsaWitness.Chip.GB10.St1bBiSpEvents
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Chip.GB10.St1bBiEqualFault
public import IsaWitness.Chip.GB10.St1bBiShortMask
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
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

open Forms.Sve.St1bBi Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000

theorem gb10_st1bBi_strict_prefix {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {y : Fields}
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode y))
    (hit₂ : (encode y) &&& st1bBi.mask = st1bBi.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (user : final.regs.PSTATE.EL ≠ EL0) (user₂ : final₂.regs.PSTATE.EL = EL0)
    (size : lanes x 128 = lanes y 128)
    (start : Sail.BitVec.addInt (Bytes.base x.rn s.regs) (x.imm4.toInt * lanes x 128) =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (y.imm4.toInt * lanes y 128))
    (mask : ∀ i : Nat, i < lanes x 128 →
        Mask.active (pValue (pg x) 16 s.regs) (width x) i =
        Mask.active (pValue (pg y) 16 s₂.regs) (width y) i)
    (enabled : 0 < ((List.range' 0 (lanes x 128)).filter fun i : Nat =>
      Mask.active (pValue (pg x) 16 s.regs) (width x) i).length) :
    dataVATraceV3 (eventDelta s final) <+: dataVATraceV3 (eventDelta s₂ final₂) ∧
    (dataVATraceV3 (eventDelta s final)).length < (dataVATraceV3 (eventDelta s₂ final₂)).length := by
  have same : ((List.range' 0 (lanes x 128)).filter fun i : Nat =>
      Mask.active (pValue (pg x) 16 s.regs) (width x) i) =
      ((List.range' 0 (lanes y 128)).filter fun i : Nat =>
      Mask.active (pValue (pg y) 16 s₂.regs) (width y) i) := by
    rw [← size]
    apply List.filter_congr
    intro i hi
    apply mask
    obtain ⟨k,bound,rfl⟩ := List.mem_range'.mp hi
    simpa using bound
  have b := (gb10_st1bBi_sp_events H₂ matched₂ aligned₂ view₂ hit₂ host₂ wb₂ ok₂ user₂ y rfl).2
  rw [gb10_sve_length matched₂] at b
  have short := gb10_st1bBi_short_mask H matched host wb aligned view hit ok user enabled
  obtain ⟨done,pre,tr⟩ := gb10_st1bBi_completed_prefix H matched host wb aligned view hit ok
  let f := fun i : Nat => (some (address x.imm4.toInt (lanes x 128) (Bytes.base x.rn s.regs) i).toNat,1,true)
  have full : dataVATraceV3 (eventDelta s₂ final₂) =
      ((List.range' 0 (lanes x 128)).filter fun i : Nat =>
        Mask.active (pValue (pg x) 16 s.regs) (width x) i).map f := by
    symm
    rw [b]
    refine Eq.trans (List.map_congr_left ?_) (congrArg (List.map _) same)
    intro i _
    have shift (base : BitVec 64) (off : Int) :
        Sail.BitVec.addInt base ((off + i) * 1) =
          Sail.BitVec.addInt (Sail.BitVec.addInt base off) i := by
      rw [Int.mul_one]
      simp only [Sail.BitVec.addInt,BitVec.ofInt_add,BitVec.add_assoc]
    change (some (Sail.BitVec.addInt (Bytes.base x.rn s.regs)
        ((x.imm4.toInt * lanes x 128 + i) * 1)).toNat,1,true) =
      (some (Sail.BitVec.addInt (Bytes.base y.rn s₂.regs)
        ((y.imm4.toInt * lanes y 128 + i) * 1)).toNat,1,true)
    rw [shift,shift (Bytes.base y.rn s₂.regs) (y.imm4.toInt * lanes y 128),start]
  rw [full]
  constructor
  · rw [tr]
    exact pre.map f
  rw [List.length_map]
  exact short

end IsaWitness.Chip.GB10
end
