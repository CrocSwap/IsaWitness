/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiEvents
public import IsaWitness.Chip.GB10.Ld1bInactiveMask
public import IsaWitness.Chip.GB10.SveEmptyMask
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.SveRecoverLanes
public import IsaWitness.Chip.GB10.Ld1bBiRecoverMask
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Chip.GB10.SveFetchWB
public import IsaWitness.Chip.GB10.SveObservedEvents
public import IsaWitness.Chip.GB10.SveInterruptEvents
public import IsaWitness.Chip.GB10.SveWordIff
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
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
private theorem normalized_rows {real : Type} [SailReal real]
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

theorem gb10_ld1bBi_mask_iff {real : Type} [SailReal real]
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
    (user₂ : final₂.regs.PSTATE.EL = EL0)
    (y : Fields) (word₂ : encode y = w₂)
    (start : Sail.BitVec.addInt (Bytes.base x.rn s.regs) (x.imm4.toInt * 16) =
      Sail.BitVec.addInt (Bytes.base y.rn s₂.regs) (y.imm4.toInt * 16)) :
    dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta s₂ final₂) ↔
    ∀ i : Nat, i < 16 → Mask.active (pValue (pg x) 16 s.regs) 8 i =
      Mask.active (pValue (pg y) 16 s₂.regs) 8 i := by
  constructor
  · intro eq i hi
    have l := gb10_ld1bBi_recover_mask H matched aligned view host wb hit ok user x word
    have r := gb10_ld1bBi_recover_mask H₂ matched₂ aligned₂ view₂ host₂ wb₂ hit₂ ok₂ user₂ y word₂
    rw [gb10_sve_length matched,eq] at l
    rw [gb10_sve_length matched₂] at r
    have mem := congrArg (fun b : BitVec 64 => i ∈ (dataVATraceV3 (eventDelta s₂ final₂)).map
      (fun row => (BitVec.ofNat 64 (row.1.getD 0) - b).toNat)) start
    exact Bool.eq_iff_iff.mpr ((l.2 i hi).symm.trans (Iff.of_eq mem) |>.trans (r.2 i hi))
  intro masks
  rw [normalized_rows H matched aligned view host wb hit ok user x word,
      normalized_rows H₂ matched₂ aligned₂ view₂ host₂ wb₂ hit₂ ok₂ user₂ y word₂,start]
  congr 1
  apply List.filter_congr
  intro i hi
  exact masks i (by simpa using hi)

end IsaWitness.Chip.GB10
end
