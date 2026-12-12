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
public import IsaWitness.Chip.GB10.SvePrefixOrder
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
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

theorem gb10_ld1bBi_completed_prefix {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    : let m := pValue (pg x) 16 s.regs
      let addr := address x.imm4.toInt 16 (Bytes.base x.rn s.regs)
      ∃ done : List Nat,
        done <+: ((List.range' 0 16).filter fun i : Nat => Mask.active m 8 i) ∧
        dataVATraceV3 (eventDelta s final) =
          done.map (fun i : Nat => (some (addr (Int.ofNat i)).toNat,1,false)) := by
  by_cases user : final.regs.PSTATE.EL = EL0
  · obtain ⟨_,_,y,enc,ptr,baseEq,tr⟩ := gb10_ld1bBi_events H matched aligned view host wb hit ok user
    cases encode_inj enc
    rw [gb10_sve_length matched] at tr baseEq
    refine ⟨_,⟨[],List.append_nil _⟩,?_⟩
    rw [tr]
    apply List.map_congr_left
    intro i hi
    have on := (List.mem_filter.mp hi).2
    have any : Mask.anyActive (pValue (pg x) 16 s.regs) 8 = true := by
      cases h : Mask.anyActive (pValue (pg x) 16 s.regs) 8
      · change Mask.active (pValue (pg x) 16 s.regs) 8 i = true at on
        rw [(ld1b_inactive_mask _).mp h,sve_active_zero] at on
        contradiction
      · rfl
    rw [baseEq any] <;> rfl
  let p : Pattern model := ⟨ld1bBiKey,ld1bBi⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  rcases (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp user with
    ⟨req,_,taken⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,dec,_⟩
  · obtain ⟨pre,_,empty⟩ := sve_poll_events H matched taken
    exact ⟨[],⟨_,rfl⟩,empty⟩
  obtain ⟨q,eq,_⟩ := sve_fetch_query (encode x) p hp hit
  obtain ⟨_,_,_,tr⟩ := gb10_sve_observed_events H reach q eq matched host aligned view ok
  rw [dec] at tr
  change dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta sX z) at tr
  rw [tr]
  rcases (gb10_ld1bBi_read_prefix H reach matched aligned view host wb hit z dec x rfl).2 with
    empty | ⟨_,done,j,rest,_,_,cut,events,_⟩
  · exact ⟨[],⟨_,rfl⟩,empty⟩
  rw [gb10_sve_length matched] at cut events
  exact ⟨done,⟨_,cut.symm⟩,events⟩

theorem gb10_ld1bBi_prefix_order {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode x))
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (mask : pValue (pg x) 16 s.regs = pValue (pg x) 16 s₂.regs)
    (baseEq : Bytes.base x.rn s.regs = Bytes.base x.rn s₂.regs)
    (count : (dataVATraceV3 (eventDelta s final)).length ≤
      (dataVATraceV3 (eventDelta s₂ final₂)).length) :
    dataVATraceV3 (eventDelta s final) <+: dataVATraceV3 (eventDelta s₂ final₂) := by
  obtain ⟨left,hl,tr⟩ := gb10_ld1bBi_completed_prefix H matched host wb aligned view hit ok
  obtain ⟨right,hr,tr₂⟩ := gb10_ld1bBi_completed_prefix H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit ok₂
  rw [← mask] at hr
  rw [← baseEq] at tr₂
  exact sve_prefix_order hl hr tr tr₂ count

end IsaWitness.Chip.GB10
end
