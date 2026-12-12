/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.St1bBrDecoderCall
public import IsaWitness.Chip.GB10.SvePartialUnique
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode
public import IsaWitness.Chip.GB10.St1bBrEventBound
public import IsaWitness.Chip.GB10.SveObservedEvents
public import IsaWitness.Chip.GB10.SveInterruptEvents
public import IsaWitness.Chip.GB10.SveWordIff
public import IsaWitness.Chip.GB10.SveGb10Length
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

theorem gb10_st1bBr_next_fault {real : Type} [SailReal real]
    {w : BitVec 32}
    {s final : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : SveFetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& st1bBr.mask = st1bBr.value)
    (ok : (__TopLevel (real := real) () : SailM Unit) s = .ok () final)
    (above : final.regs.PSTATE.EL ≠ EL0)
    (count : 0 < (dataVATraceV3 (eventDelta s final)).length)
    (x : Fields) (encoded : encode x = w) :
    let m := pValue (pg x) 16 s.regs
    let enabled := (List.range' 0 (lanes x 128)).filter fun j : Nat => Mask.active m (width x) j
    let addr := address (Bytes.base x.rn s.regs,offset x.rm s.regs)
    let rows := dataVATraceV3 (eventDelta s final)
    ∃ i done rest drawn sF sX z u, ∃ (d : AccessDescriptor) (byte : BitVec 8),
      enabled = done ++ i :: rest ∧ (enabled.drop rows.length).head? = some i ∧
      i < lanes x 128 ∧ Mask.active m (width x) i = true ∧
      rows = done.map (fun j : Nat => (some (addr (Int.ofNat j)).toNat,1,true)) ∧
      some (addr (Int.ofNat i)).toNat ∉ rows.map Prod.fst ∧
      ReachExec s sF sX drawn w ∧
      (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      rows = dataVATraceV3 (eventDelta sX z) ∧
      Mem_set (addr (Int.ofNat i)) 1 d byte u = .error (.User (.Error_ExceptionTaken ())) z := by
  let p : Pattern model := ⟨st1bBrKey,st1bBr⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  rcases (gb10_sve_word_iff H matched aligned view p hp hit ok).2.1.mp above with
    ⟨req,_,taken⟩ | ⟨_,drawn,sF,sX,reach,_,ex,z,dec,_⟩
  · obtain ⟨pre,_,empty⟩ := sve_poll_events H matched taken
    simp [empty] at count
  obtain ⟨q,eq,_⟩ := sve_fetch_query w p hp hit
  have ev := gb10_sve_observed_events H reach q eq matched host aligned view ok
  simp only [dec,resultState] at ev
  rw [ev.2.2.2] at count
  rcases (gb10_st1bBr_decoder_call H reach matched host wb aligned view hit z dec).2 with
    silent | ⟨y,word,_,done,i,rest,cut,trace,rfl,u,d,byte,call⟩
  · simp [silent] at count
  have same : y = x := encode_inj (word.trans encoded.symm)
  subst y
  rw [gb10_sve_length matched] at cut
  let m := pValue (pg x) 16 s.regs
  let active := fun j : Nat => Mask.active m (width x) j
  change (List.range' 0 (lanes x 128)).filter active = done ++ i :: rest at cut
  have bound := (st1bBr_lanes_bound x s.regs).1
  rw [gb10_sve_length matched] at bound
  change lanes x 128 ≤ 16 at bound
  have observed := ev.2.2.2.trans trace
  have unseen := (sve_fault_prefix_unique (Bytes.base x.rn s.regs)
    (offset x.rm s.regs).toNat (lanes x 128) active (by omega) cut (wr := true) observed).2.2.2.2
  have hi : i ∈ (List.range' 0 (lanes x 128)).filter active := by rw [cut]; simp
  obtain ⟨lt,on⟩ := List.mem_filter.mp hi
  refine ⟨i,done,rest,drawn,sF,sX,z,u,d,byte,cut,?_,by simpa using lt,on,observed,
    unseen,reach,dec,ev.2.2.2,call⟩
  change (((List.range' 0 (lanes x 128)).filter active).drop _).head? = some i
  rw [cut,observed,List.length_map,List.drop_left,List.head?_cons]

end IsaWitness.Chip.GB10
end
