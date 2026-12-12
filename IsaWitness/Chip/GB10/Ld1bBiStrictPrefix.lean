/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiPrefixOrder
public import IsaWitness.Chip.GB10.Ld1bBiShortMask
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

set_option maxRecDepth 16000

open Forms.Sve.Ld1bBi Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000
private theorem retired_rows {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0)
    (x : Fields) (word : encode x = w) :
    let start := Sail.BitVec.addInt (Bytes.base x.rn s.regs) (x.imm4.toInt * 16)
    dataVATraceV3 (eventDelta s final) =
      ((List.range' 0 16).filter fun i : Nat => Mask.active (pValue (pg x) 16 s.regs) 8 i).map
        (fun i : Nat => (some (Sail.BitVec.addInt start i).toNat,1,false)) := by
  obtain ⟨_,_,y,enc,ptr,baseEq,events⟩ :=
    gb10_ld1bBi_events H matched aligned view host wb hit ok user
  cases encode_inj (word.trans enc.symm)
  rw [gb10_sve_length matched] at events baseEq
  rw [events]
  apply List.map_congr_left
  intro i hi
  let m := pValue (pg x) 16 s.regs
  have on : Mask.active m 8 i = true := (List.mem_filter.mp hi).2
  have any : Mask.anyActive m 8 = true := by
    cases h : Mask.anyActive m 8
    · rw [(ld1b_inactive_mask m).mp h,sve_active_zero] at on
      contradiction
    · rfl
  rw [baseEq any]
  generalize b : Bytes.base x.rn s.regs = base
  change (some (Sail.BitVec.addInt base ((x.imm4.toInt * 16 + i) * 1)).toNat,1,false) =
    (some (Sail.BitVec.addInt (Sail.BitVec.addInt base (x.imm4.toInt * 16)) i).toNat,1,false)
  simp only [Int.mul_one,Sail.BitVec.addInt,BitVec.ofInt_add,BitVec.add_assoc]

theorem gb10_ld1bBi_strict_prefix {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL = EL0)
    (x : Fields) (word : encode x = w)
    {w₂ : BitVec 32}
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some w₂)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (hit₂ : w₂ &&& ld1bBi.mask = ld1bBi.value)
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (user₂ : final₂.regs.PSTATE.EL ≠ EL0)
    (y : Fields) (word₂ : encode y = w₂)
    (start : Sail.BitVec.addInt (Bytes.base x.rn s.regs) (x.imm4.toInt * 16) =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (y.imm4.toInt * 16))
    (masks : ∀ i : Nat, i < 16 → Mask.active (pValue (pg x) 16 s.regs) 8 i =
      Mask.active (pValue (pg y) 16 s₂.regs) 8 i)
    (positive : 0 < ((List.range' 0 16).filter fun i : Nat =>
      Mask.active (pValue (pg x) 16 s.regs) 8 i).length) :
    dataVATraceV3 (eventDelta s₂ final₂) <+: dataVATraceV3 (eventDelta s final) ∧
    (dataVATraceV3 (eventDelta s₂ final₂)).length < (dataVATraceV3 (eventDelta s final)).length := by
  subst w₂
  have same : ((List.range' 0 16).filter fun i : Nat => Mask.active (pValue (pg x) 16 s.regs) 8 i) =
      ((List.range' 0 16).filter fun i : Nat => Mask.active (pValue (pg y) 16 s₂.regs) 8 i) :=
    List.filter_congr fun i hi => masks i (by simpa using hi)
  rw [retired_rows H matched aligned view host wb hit ok user x word,start,same]
  rw [same] at positive
  constructor
  · obtain ⟨done,cut,rows⟩ :=
      gb10_ld1bBi_completed_prefix H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂
    rw [rows]
    have addr (i : Nat) : address y.imm4.toInt 16 (Bytes.base y.rn s₂.regs) (Int.ofNat i) =
        Sail.BitVec.addInt (Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (y.imm4.toInt * 16)) i := by
      generalize Bytes.base y.rn s₂.regs = b
      change Sail.BitVec.addInt b ((y.imm4.toInt * 16 + i) * 1) = _
      simp only [Int.mul_one,Sail.BitVec.addInt,BitVec.ofInt_add,BitVec.add_assoc]
    simp only [addr]
    exact List.IsPrefix.map _ cut
  · rw [List.length_map]
    exact gb10_ld1bBi_short_mask H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit₂ ok₂ user₂ positive

end IsaWitness.Chip.GB10
end
