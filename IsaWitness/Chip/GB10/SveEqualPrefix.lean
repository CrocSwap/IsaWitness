/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveGb10Length
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.St1bBrErrorPrefix
public import IsaWitness.Chip.GB10.St1bBrInitialEvents
public import IsaWitness.Chip.GB10.SveObservedEvents
public import IsaWitness.Chip.GB10.SveInterruptEvents
public import IsaWitness.Chip.GB10.SveWordIff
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

theorem sve_equal_prefix {enabled left right : List Nat}
    {f g : Nat → Option Nat × Nat × Bool}
    (hl : left <+: enabled) (hr : right <+: enabled)
    (eq : (left.map f).length = (right.map g).length) : left = right := by
  rw [List.length_map,List.length_map] at eq
  obtain ⟨l,rfl⟩ := hl
  obtain ⟨r,h⟩ := hr
  have t := congrArg (List.take left.length) h
  rw [List.take_left,eq,List.take_left] at t
  exact t.symm

private theorem completed_prefix {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    : let m := pValue (pg x) 16 s.regs
      let addr := address (Bytes.base x.rn s.regs,offset x.rm s.regs)
      ∃ done : List Nat,
        done <+: ((List.range' 0 (lanes x 128)).filter fun i : Nat => Mask.active m (width x) i) ∧
        dataVATraceV3 (eventDelta s final) =
          done.map (fun i : Nat => (some (addr (Int.ofNat i)).toNat,1,true)) := by
  by_cases user : final.regs.PSTATE.EL = EL0
  · obtain ⟨_,_,_,y,word,_,tr⟩ := gb10_st1bBr_initial_events H matched host wb aligned view hit ok user
    obtain rfl := encode_inj word
    rw [gb10_sve_length matched] at tr
    exact ⟨_,⟨[],List.append_nil _⟩,tr⟩
  let p : Pattern model := ⟨st1bBrKey,st1bBr⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  rcases (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp user with
    ⟨req,_,taken⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,dec,_⟩
  · obtain ⟨pre,_,empty⟩ := sve_poll_events H matched taken
    exact ⟨[],⟨_,rfl⟩,empty⟩
  obtain ⟨q,eq,_⟩ := sve_fetch_query (encode x) p hp hit
  have ev := gb10_sve_observed_events H reach q eq matched host aligned view ok
  simp only [dec,resultState] at ev
  rw [ev.2.2.2]
  rcases (gb10_st1bBr_error_prefix H reach matched host wb aligned view hit z dec).2 with
    silent | ⟨y,word,_,done,i,rest,cut,trace⟩
  · exact ⟨[],⟨_,rfl⟩,silent⟩
  obtain rfl := encode_inj word
  rw [gb10_sve_length matched] at cut
  exact ⟨done,⟨_,cut.symm⟩,trace⟩

theorem gb10_st1bBr_equal_prefix {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode x))
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (mask : pValue (pg x) 16 s.regs = pValue (pg x) 16 s₂.regs)
    (count : (dataVATraceV3 (eventDelta s final)).length =
      (dataVATraceV3 (eventDelta s₂ final₂)).length) :
    let m := pValue (pg x) 16 s.regs
    let addr := address (Bytes.base x.rn s.regs,offset x.rm s.regs)
    let addr₂ := address (Bytes.base x.rn s₂.regs,offset x.rm s₂.regs)
    ∃ done : List Nat,
      done <+: ((List.range' 0 (lanes x 128)).filter fun i : Nat => Mask.active m (width x) i) ∧
      dataVATraceV3 (eventDelta s final) =
        done.map (fun i : Nat => (some (addr (Int.ofNat i)).toNat,1,true)) ∧
      dataVATraceV3 (eventDelta s₂ final₂) =
        done.map (fun i : Nat => (some (addr₂ (Int.ofNat i)).toNat,1,true)) := by
  obtain ⟨left,hl,tr⟩ := completed_prefix H matched host wb aligned view hit ok
  obtain ⟨right,hr,tr₂⟩ := completed_prefix H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit ok₂
  rw [← mask] at hr
  rw [tr,tr₂] at count
  obtain rfl := sve_equal_prefix hl hr count
  exact ⟨_,hl,tr,tr₂⟩

end IsaWitness.Chip.GB10
end
