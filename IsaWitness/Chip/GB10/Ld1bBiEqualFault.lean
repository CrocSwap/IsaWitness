/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveGb10Length
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Encode
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.SveEqualPrefix
public import IsaWitness.Chip.GB10.Ld1bBiReadPrefix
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

open Forms.Sve.Ld1bBi Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000

private theorem fault_prefix {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (above : final.regs.PSTATE.EL ≠ EL0)
    : let m := pValue (pg x) 16 s.regs
      let addr := address x.imm4.toInt 16 (Bytes.base x.rn s.regs)
      ∃ done : List Nat,
        done <+: ((List.range' 0 16).filter fun i : Nat => Mask.active m 8 i) ∧
        dataVATraceV3 (eventDelta s final) =
          done.map (fun i : Nat => (some (addr i).toNat,1,false)) := by
  let p : Pattern model := ⟨ld1bBiKey,ld1bBi⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  rcases (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp above with
    ⟨req,_,taken⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,dec,_⟩
  · obtain ⟨pre,_,empty⟩ := sve_poll_events H matched taken
    exact ⟨[],⟨_,rfl⟩,empty⟩
  obtain ⟨q,eq,_⟩ := sve_fetch_query (encode x) p hp hit
  have ev := gb10_sve_observed_events H reach q eq matched host aligned view ok
  simp only [dec,resultState] at ev
  rw [ev.2.2.2]
  rcases (gb10_ld1bBi_read_prefix H reach matched aligned view host wb hit z dec x rfl).2 with
    silent | ⟨_,done,i,rest,_,_,cut,trace,_⟩
  · exact ⟨[],⟨_,rfl⟩,silent⟩
  rw [gb10_sve_length matched] at cut trace
  exact ⟨done,⟨_,cut.symm⟩,trace⟩

theorem gb10_ld1bBi_equal_fault {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& ld1bBi.mask = ld1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (above : final.regs.PSTATE.EL ≠ EL0)
    {s₂ final₂ : State} {c₂ : Translate.Cfg} {acc₂ : AccessDescriptor}
    (H₂ : SveFetchHyp s₂ c₂ acc₂) (matched₂ : MatchesChipFull gb10 s₂.regs)
    (host₂ : Translate.runVal (TranslationRegime EL0) s₂ = some .Regime_EL20) (wb₂ : WBMap s₂)
    (aligned₂ : s₂.regs._PC.toNat % 4 = 0) (view₂ : fetchWord? s₂ s₂.regs._PC = some (encode x))
    (ok₂ : (__TopLevel (real := real) () : SailM Unit) s₂ = .ok () final₂)
    (above₂ : final₂.regs.PSTATE.EL ≠ EL0)
    (mask : ∀ i : Nat, Mask.active (pValue (pg x) 16 s.regs) 8 i =
      Mask.active (pValue (pg x) 16 s₂.regs) 8 i)
    (count : (dataVATraceV3 (eventDelta s final)).length =
      (dataVATraceV3 (eventDelta s₂ final₂)).length) :
    let m := pValue (pg x) 16 s.regs
    let addr := address x.imm4.toInt 16 (Bytes.base x.rn s.regs)
    let addr₂ := address x.imm4.toInt 16 (Bytes.base x.rn s₂.regs)
    ∃ done : List Nat,
      done <+: ((List.range' 0 16).filter fun i : Nat => Mask.active m 8 i) ∧
      dataVATraceV3 (eventDelta s final) =
        done.map (fun i : Nat => (some (addr i).toNat,1,false)) ∧
      dataVATraceV3 (eventDelta s₂ final₂) =
        done.map (fun i : Nat => (some (addr₂ i).toNat,1,false)) := by
  obtain ⟨left,hl,tr⟩ := fault_prefix H matched host wb aligned view hit ok above
  obtain ⟨right,hr,tr₂⟩ := fault_prefix H₂ matched₂ host₂ wb₂ aligned₂ view₂ hit ok₂ above₂
  simp only [← mask] at hr
  rw [tr,tr₂] at count
  obtain rfl := sve_equal_prefix hl hr count
  exact ⟨_,hl,tr,tr₂⟩

end IsaWitness.Chip.GB10
end
