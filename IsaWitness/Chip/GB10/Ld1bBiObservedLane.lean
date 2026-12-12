/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBiEvents
public import IsaWitness.Chip.GB10.Ld1bInactiveMask
public import IsaWitness.Chip.GB10.SveEmptyMask
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.Ld1bBiFaultUnique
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
theorem gb10_ld1bBi_observed_lane {real : Type} [SailReal real]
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
      row = (some (addr i).toNat,1,false) := by
  intro x word n m addr row hrow
  have source (i : Nat) (hi : i ∈ (List.range' 0 n).filter (fun i : Nat => Mask.active m 8 i)) :
      i < n ∧ Mask.active m 8 i = true := by
    obtain ⟨range,active⟩ := List.mem_filter.mp hi
    exact ⟨by simpa using (List.mem_range'_1.mp range).2,active⟩
  by_cases user : final.regs.PSTATE.EL = EL0
  · obtain ⟨_,_,y,enc,ptr,baseEq,events⟩ :=
      gb10_ld1bBi_events H matched aligned view host wb hit ok user
    cases encode_inj (word.trans enc.symm)
    rw [events] at hrow
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hrow
    obtain ⟨lt,on⟩ := source i hi
    have any : Mask.anyActive m 8 = true := by
      cases h : Mask.anyActive m 8
      · rw [(ld1b_inactive_mask m).mp h,sve_active_zero] at on
        contradiction
      · rfl
    rw [baseEq any]
    exact ⟨i,lt,on,rfl⟩
  let p : Pattern model := ⟨ld1bBiKey,ld1bBi⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  have paths := (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp user
  rcases paths with ⟨_,_,taken⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,dec,_⟩
  · obtain ⟨_,_,empty⟩ := sve_poll_events H matched taken
    simp [empty] at hrow
  obtain ⟨q,eq,_⟩ := sve_fetch_query w p hp hit
  obtain ⟨_,_,_,tr⟩ := gb10_sve_observed_events H reach q eq matched host aligned view ok
  rw [dec] at tr
  change dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta sX z) at tr
  rw [tr] at hrow
  rcases (gb10_ld1bBi_read_prefix H reach matched aligned view host wb hit z dec x word).2 with
    empty | ⟨_,done,j,rest,_,_,cut,events,_⟩
  · simp [empty] at hrow
  rw [events] at hrow
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hrow
  obtain ⟨lt,on⟩ := source i (cut.symm ▸ List.mem_append_left _ hi)
  exact ⟨i,lt,on,rfl⟩

end IsaWitness.Chip.GB10
end
