/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveEqualPrefix
public import IsaWitness.Chip.GB10.SveFetchWB
import all IsaWitness.Chip.GB10.SveFetchRegisters
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveGb10Length
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.Ld1bBrErrorPrefix
public import IsaWitness.Chip.GB10.Ld1bBrEvents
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

open Forms.Sve.Ld1bBr Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000

theorem gb10_ld1bBr_completed_prefix {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& ld1bBr.mask = ld1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    : let m := pValue (pg x) 16 s.regs
      let addr := address (Bytes.base x.rn s.regs,offset x.rm s.regs)
      ∃ done : List Nat,
        done <+: ((List.range' 0 16).filter fun i : Nat => Mask.active m 8 i) ∧
        dataVATraceV3 (eventDelta s final) =
          done.map (fun i : Nat => (some (addr (Int.ofNat i)).toNat,1,false)) := by
  by_cases user : final.regs.PSTATE.EL = EL0
  · obtain ⟨_,_,y,word,_,tr⟩ := gb10_ld1bBr_events H matched aligned view host wb hit ok user
    obtain rfl := encode_inj word
    rw [gb10_sve_length matched] at tr
    exact ⟨_,⟨[],List.append_nil _⟩,tr⟩
  let p : Pattern model := ⟨ld1bBrKey,ld1bBr⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  rcases (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp user with
    ⟨req,_,taken⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,dec,_⟩
  · obtain ⟨pre,_,empty⟩ := sve_poll_events H matched taken
    exact ⟨[],⟨_,rfl⟩,empty⟩
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query (encode x) p hp hit
  have ev := gb10_sve_observed_events H reach q eq matched host aligned view ok
  simp only [dec,resultState] at ev
  rw [ev.2.2.2]
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have mt := sve_fetch_match H reach matched
  have ready := sve_fetch_ready ld1bBr (by decide +kernel) rfl H reach
  obtain ⟨hostX,wbX⟩ := sve_fetch_wb H reach aligned view host wb
  rw [← eq] at dec
  obtain ⟨y,word,_,partialRows⟩ := gb10_ld1bBr_error_prefix q sX sel ready phase
    inv.1.1.2.1.2 mt ram access inv hostX wbX z dec
  obtain rfl := encode_inj (word.trans eq)
  rcases partialRows with empty | ⟨done,i,rest,cut,trace,_⟩
  · exact ⟨[],⟨_,rfl⟩,empty⟩
  obtain ⟨_,g,pr,_⟩ := sve_stage_one_entry H reach aligned view
  have sp := SveFetchExample.setup_field (fun r => r.SP_EL0)
    ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) H reach
  unfold pValue at cut
  unfold Bytes.base offset at trace
  rw [gb10_sve_length mt,pr] at cut
  rw [sp,g] at trace
  exact ⟨done,⟨_,cut.symm⟩,trace⟩

theorem gb10_ld1bBr_equal_prefix {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& ld1bBr.mask = ld1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode x))
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (mask : ∀ i : Nat, i < 16 →
      Mask.active (pValue (pg x) 16 s.regs) 8 i =
      Mask.active (pValue (pg x) 16 s₂.regs) 8 i)
    (count : (dataVATraceV3 (eventDelta s final)).length =
      (dataVATraceV3 (eventDelta s₂ final₂)).length) :
    let m := pValue (pg x) 16 s.regs
    let addr := address (Bytes.base x.rn s.regs,offset x.rm s.regs)
    let addr₂ := address (Bytes.base x.rn s₂.regs,offset x.rm s₂.regs)
    ∃ done : List Nat,
      done <+: ((List.range' 0 16).filter fun i : Nat => Mask.active m 8 i) ∧
      dataVATraceV3 (eventDelta s final) =
        done.map (fun i : Nat => (some (addr (Int.ofNat i)).toNat,1,false)) ∧
      dataVATraceV3 (eventDelta s₂ final₂) =
        done.map (fun i : Nat => (some (addr₂ (Int.ofNat i)).toNat,1,false)) := by
  obtain ⟨left,hl,tr⟩ := gb10_ld1bBr_completed_prefix H matched host wb aligned view hit ok
  obtain ⟨right,hr,tr₂⟩ := gb10_ld1bBr_completed_prefix H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit ok₂
  have same : ((List.range' 0 16).filter fun i : Nat =>
      Mask.active (pValue (pg x) 16 s.regs) 8 i) =
      ((List.range' 0 16).filter fun i : Nat =>
      Mask.active (pValue (pg x) 16 s₂.regs) 8 i) := by
    apply List.filter_congr
    intro i hi
    apply mask
    obtain ⟨k,bound,rfl⟩ := List.mem_range'.mp hi
    simpa using bound
  rw [← same] at hr
  rw [tr,tr₂] at count
  obtain rfl := sve_equal_prefix hl hr count
  exact ⟨_,hl,tr,tr₂⟩

end IsaWitness.Chip.GB10
end
