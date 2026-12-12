/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.Forms.Sve.Bytes.Base
public import IsaWitness.Chip.GB10.SveFetchWB
public import IsaWitness.Chip.GB10.SveSuccessEvents
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Chip.GB10.SvePartialUnique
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
theorem gb10_ld1bBr_next_fault {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (hit : w &&& ld1bBr.mask = ld1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL ≠ EL0)
    (count : 0 < (dataVATraceV3 (eventDelta s final)).length)
    (x : Fields) (encoded : encode x = w) :
    let mask := pValue (pg x) 16 s.regs
    let enabled := (List.range' 0 16).filter fun j : Nat => Mask.active mask 8 j
    let addr := address (Bytes.base x.rn s.regs,offset x.rm s.regs)
    let rows := dataVATraceV3 (eventDelta s final)
    ∃ (i : Nat) (done rest : List Nat) (drawn : __InstrEnc × BitVec 32)
      (sF sX z u : State) (ex : exception) (d : AccessDescriptor),
      enabled = done ++ i :: rest ∧ (enabled.drop rows.length).head? = some i ∧
      i < 16 ∧ Mask.active mask 8 i = true ∧
      rows = done.map (fun j : Nat => (some (addr j).toNat,1,false)) ∧
      some (addr i).toNat ∉ rows.map Prod.fst ∧
      ReachExec s sF sX drawn w ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z ∧
      rows = dataVATraceV3 (eventDelta sX z) ∧
      Mem_read (addr i) 1 d u = .error (.User (.Error_ExceptionTaken ())) z := by
  let p : Pattern model := ⟨ld1bBrKey,ld1bBr⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  have paths := (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp user
  rcases paths with ⟨_,_,taken⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,dec,_⟩
  · obtain ⟨pre,_,empty⟩ := sve_poll_events H matched taken
    simp [empty] at count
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
  rw [tr] at count
  obtain ⟨_,g,pr,_⟩ := sve_stage_one_entry H reach aligned view
  have sp := SveFetchExample.setup_field (fun r => r.SP_EL0)
    ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) H reach
  unfold pValue Bytes.base offset at partialReads
  rw [SveFetchExample.length_frame H reach,pr,g,sp] at partialReads
  rcases partialReads with empty | ⟨done,i,rest,cut,events,u,d,call⟩
  · simp [empty] at count
  rw [gb10_sve_length matched] at cut
  let m := pValue (pg x) 16 s.regs
  let active := fun j : Nat => Mask.active m 8 j
  change (List.range' 0 16).filter active = done ++ i :: rest at cut
  have observed := tr.trans events
  have unseen := (sve_fault_prefix_unique (Bytes.base x.rn s.regs)
    (offset x.rm s.regs).toNat 16 active (by decide) cut (wr := false) observed).2.2.2.2
  have memi : i ∈ (List.range' 0 16).filter active := by rw [cut]; simp
  obtain ⟨lt,on⟩ := List.mem_filter.mp memi
  rw [eq] at dec
  refine ⟨i,done,rest,drawn,sF,sX,z,u,ex,d,cut,?_,by simpa using lt,on,observed,
    unseen,reach,dec,tr,call⟩
  change (((List.range' 0 16).filter active).drop _).head? = some i
  rw [cut,observed,List.length_map,List.drop_left,List.head?_cons]

end IsaWitness.Chip.GB10
end
