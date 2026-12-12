/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.St1bBrRecoverMask
public import IsaWitness.Chip.GB10.St1bBrInitialEvents
public import IsaWitness.Chip.GB10.SveGb10Length
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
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

open Forms.Sve.St1bBr Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000

private theorem normalized_trace {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0)
    : let m := pValue (pg x) 16 s.regs
      let start := Sail.BitVec.addInt (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat
      dataVATraceV3 (eventDelta s final) =
        ((List.range' 0 (lanes x 128)).filter fun i : Nat => Mask.active m (width x) i).map
          (fun i : Nat => (some (Sail.BitVec.addInt start i).toNat,1,true)) := by
  obtain ⟨_,_,_,y,word,_,tr⟩ := gb10_st1bBr_initial_events H matched host wb aligned view hit ok user
  have eq : y = x := encode_inj word
  subst y
  rw [gb10_sve_length matched] at tr
  intro m start
  rw [tr]
  apply List.map_congr_left
  intro i _
  have addr : address (Bytes.base x.rn s.regs,offset x.rm s.regs) (Int.ofNat i) = Sail.BitVec.addInt start i := by
    change Sail.BitVec.addInt (Bytes.base x.rn s.regs) (((offset x.rm s.regs).toNat + (i : Int)) * 1) = _
    simp only [start,Int.mul_one,Sail.BitVec.addInt,BitVec.ofInt_add,BitVec.add_assoc]
  rw [addr]

theorem gb10_st1bBr_mask_iff {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0)
    {y : Fields}
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode y))
    (hit₂ : (encode y) &&& st1bBr.mask = st1bBr.value)
    (widthEq : width x = width y)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (user₂ : final₂.regs.PSTATE.EL = EL0)
    (start : Sail.BitVec.addInt (Bytes.base x.rn s.regs) (offset x.rm s.regs).toNat =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (offset y.rm s₂.regs).toNat) :
    dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta s₂ final₂) ↔
      ∀ i : Nat, i < lanes x 128 →
        Mask.active (pValue (pg x) 16 s.regs) (width x) i =
        Mask.active (pValue (pg y) 16 s₂.regs) (width y) i := by
  have lanesEq : lanes x 128 = lanes y 128 := by unfold lanes; rw [widthEq]
  constructor
  · intro tr i hi
    have l := (gb10_st1bBr_recover_mask H matched host wb aligned view hit ok user x rfl).2 i
    have r := (gb10_st1bBr_recover_mask H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂ user₂ y rfl).2 i
    rw [tr,start] at l
    rw [← lanesEq] at r
    exact Bool.eq_iff_iff.mpr (by simpa only [hi,true_and] using l.symm.trans r)
  · intro masks
    have l := normalized_trace H matched host wb aligned view hit ok user
    have r := normalized_trace H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂ user₂
    dsimp only at l r
    rw [start] at l
    rw [← lanesEq] at r
    rw [l,r]
    apply congrArg (List.map _)
    exact List.filter_congr fun i hi => masks i (by simpa using hi)

end IsaWitness.Chip.GB10
end
