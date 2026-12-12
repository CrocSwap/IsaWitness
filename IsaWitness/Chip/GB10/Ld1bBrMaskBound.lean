/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.Forms.Sve.Bytes.Base
public import IsaWitness.Chip.GB10.SveFetchWB
public import IsaWitness.Chip.GB10.SveSuccessEvents
public import IsaWitness.Chip.GB10.Ld1bBrEvents
public import IsaWitness.Chip.GB10.Ld1bBrErrorPrefix
public import IsaWitness.Chip.GB10.SveObservedEvents
public import IsaWitness.Chip.GB10.SveInterruptEvents
public import IsaWitness.Chip.GB10.SveWordIff
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Chip.GB10.SvePatternFrame
public import IsaWitness.Chip.GB10.SvePatternNext
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.Ld1bBrPatternWalk
public import IsaWitness.Chip.GB10.Ld1bBrStageOneFrame
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.SveWordRetires
public import IsaWitness.Chip.GB10.SveRetiredMemory
public import IsaWitness.Chip.GB10.SveRetiredRegs
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.Exception.SvcDecode IsaWitness.Std.Translate

open Forms.Sve Forms.Sve.Ld1bBr SimdLength Forms.Sve.Bytes
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

open IsaWitness.Std.Leak
theorem gb10_ld1bBr_mask_bound {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& ld1bBr.mask = ld1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (x : Fields) (encoded : encode x = w) :
    let n := Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)
    let mask := pValue (pg x) n s.regs
    let enabled := (List.range' 0 n).filter fun i : Nat => Mask.active mask 8 i
    let a := (Bytes.base x.rn s.regs,offset x.rm s.regs)
    let rows := dataVATraceV3 (eventDelta s final)
    rows.length ≤ enabled.length ∧
      rows = (enabled.take rows.length).map (fun i : Nat => (some (address a i).toNat,1,false)) := by
  by_cases user : final.regs.PSTATE.EL = EL0
  · obtain ⟨_,_,y,word,_,tr⟩ := gb10_ld1bBr_events H matched aligned view host wb hit ok user
    have same : y = x := encode_inj (word.trans encoded.symm)
    subst y
    dsimp only
    rw [tr,List.length_map,List.take_length]
    exact ⟨Nat.le_refl _,rfl⟩
  let p : Pattern model := ⟨ld1bBrKey,ld1bBr⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  have paths := (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp user
  rcases paths with ⟨_,_,taken⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,dec,_⟩
  · obtain ⟨pre,_,empty⟩ := sve_poll_events H matched taken
    simp [empty]
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  obtain ⟨pre,_,_,tr⟩ := gb10_sve_observed_events H reach q eq matched host aligned view ok
  rw [dec] at tr
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have mt := sve_fetch_match H reach matched
  have ready := sve_fetch_ready ld1bBr (by decide +kernel) rfl H reach
  obtain ⟨hostX,wbX⟩ := sve_fetch_wb H reach aligned view host wb
  rw [← eq] at dec
  obtain ⟨y,word,_,partialReads⟩ := gb10_ld1bBr_error_prefix q sX sel ready phase
    inv.1.1.2.1.2 mt ram access inv hostX wbX z dec
  have same : y = x := encode_inj ((word.trans eq).trans encoded.symm)
  subst y
  change dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta sX z) at tr
  dsimp only
  rw [tr]
  obtain ⟨_,g,pr,_⟩ := sve_stage_one_entry H reach aligned view
  have sp := SveFetchExample.setup_field (fun r => r.SP_EL0)
    ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) H reach
  unfold pValue Bytes.base offset at partialReads ⊢
  rw [SveFetchExample.length_frame H reach,pr,g,sp] at partialReads
  rcases partialReads with empty | ⟨done,i,rest,cut,events,_⟩
  · simp [empty]
  rw [events,List.length_map,cut,List.take_left,List.length_append]
  exact ⟨Nat.le_add_right _ _,rfl⟩

end IsaWitness.Chip.GB10
end
