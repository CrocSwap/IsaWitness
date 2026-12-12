/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SvePartialUnique
public import IsaWitness.Chip.GB10.SveStrictPrefix
import IsaWitness.Std.Forms.Sve.St1bBi.Access
import all IsaWitness.Std.Forms.Sve.Bytes.Store
public import IsaWitness.Chip.GB10.SveFetchWB
import all IsaWitness.Chip.GB10.SveFetchRegisters
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SveGb10Length
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.St1bBiErrorPrefix
public import IsaWitness.Chip.GB10.St1bBiSpEvents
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

open Forms.Sve.St1bBi Forms.Sve Forms.Sve.Bytes SimdLength

open Leak
set_option maxHeartbeats 1200000

theorem gb10_st1bBi_next_fault {real : Type} [SailReal real]
    {x : Fields}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some (encode x))
    (hit : (encode x) &&& st1bBi.mask = st1bBi.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (user : final.regs.PSTATE.EL ≠ EL0)
    (pos : 0 < (dataVATraceV3 (eventDelta s final)).length) :
    let n := lanes x 128
    let addr := address x.imm4.toInt n (Bytes.base x.rn s.regs)
    let m := pValue (pg x) 16 s.regs
    ∃ (done : List Nat) (i : Nat) (rest : List Nat) (u z : State) (d : AccessDescriptor)
        (drawn : __InstrEnc × BitVec 32) (sF sX : State),
      ReachExec s sF sX drawn (encode x) ∧
      (__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      dataVATraceV3 (eventDelta s final) = dataVATraceV3 (eventDelta sX z) ∧
      ((List.range' 0 n).filter fun j : Nat => Mask.active m (width x) j) = done ++ i :: rest ∧
      dataVATraceV3 (eventDelta s final) = done.map (fun j : Nat => (some (addr j).toNat,1,true)) ∧
      some (addr i).toNat ∉ (dataVATraceV3 (eventDelta s final)).map Prod.fst ∧
      EventsPrefix z final ∧
      Mem_set (addr i) 1 d (lowByte (zValue (zt x) 128 s.regs) (width x) i) u =
        .error (.User (.Error_ExceptionTaken ())) z := by
  let p : Pattern model := ⟨st1bBiKey,st1bBi⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  rcases (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp user with
    ⟨req,_,taken⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,dec,_⟩
  · obtain ⟨pre,_,empty⟩ := sve_poll_events H matched taken
    simp [empty] at pos
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query (encode x) p hp hit
  have ev := gb10_sve_observed_events H reach q eq matched host aligned view ok
  simp only [dec,resultState] at ev
  rw [ev.2.2.2] at pos
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have mt := sve_fetch_match H reach matched
  have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
  obtain ⟨hostX,wbX⟩ := sve_fetch_wb H reach aligned view host wb
  have decoded := dec
  rw [← eq] at dec
  obtain ⟨y,word,_,partialRows⟩ := gb10_st1bBi_error_prefix q sX sel ready phase
    inv.1.1.2.1.2 mt ram access inv hostX wbX z dec
  obtain rfl := encode_inj (word.trans eq)
  rcases partialRows with empty | ⟨taken,done,i,rest,u,d,cut,trace,call⟩
  · simp [empty] at pos
  obtain ⟨_,g,pr,zr⟩ := sve_stage_one_entry H reach aligned view
  have sp := SveFetchExample.setup_field (fun r => r.SP_EL0)
    ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) H reach
  unfold pValue at cut
  unfold Bytes.base at trace call
  unfold zValue at call
  rw [gb10_sve_length mt,pr] at cut
  rw [gb10_sve_length mt,sp,g] at trace
  rw [gb10_sve_length mt,sp,g,zr,taken] at call
  have bound := sve_gb10_lanes matched (width_valid y)
  rw [gb10_sve_length matched] at bound
  have lim : lanes y 128 ≤ 16 := bound
  rw [taken] at decoded
  refine ⟨done,i,rest,u,z,d,drawn,sF,sX,reach,decoded,ev.2.2.2,cut,ev.2.2.2.trans trace,?_,ev.2.2.1,call⟩
  rw [ev.2.2.2]
  exact (sve_fault_prefix_unique (Bytes.base y.rn s.regs) (y.imm4.toInt * lanes y 128)
    (lanes y 128) _ (by omega) cut trace).2.2.2.2

end IsaWitness.Chip.GB10
end
