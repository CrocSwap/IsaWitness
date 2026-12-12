/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBrInitialEvents
public import IsaWitness.Chip.GB10.St1bBrFinishErrorPrefix
import all IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Chip.GB10.SveAbortTrace
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Chip.GB10.SveFetchLength
import all IsaWitness.Chip.GB10.SveFetchRegisters
public import IsaWitness.Chip.GB10.SveStageOneEntry
public import IsaWitness.Chip.GB10.SvePatternFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Chip.GB10.SveDecoderErrorEvents
import all IsaWitness.Std.Base.Readiness
public import IsaWitness.Chip.GB10.SveMemoryLevel
public import IsaWitness.Chip.GB10.St1bBrFinishTaken
import IsaWitness.Std.Forms.Sve.St1bBr.Binding
import IsaWitness.Std.Forms.Sve.St1bBr.Decode
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public import IsaWitness.Chip.GB10.St1bBrEntryRelease
import IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open Forms.Sve Forms.Sve.St1bBr Forms.Sve.Bytes RegistryV2.Sve SimdLength
set_option autoImplicit false

open RegistryV2 Cycle Cycle.Proof

open Leak
set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

theorem gb10_st1bBr_error_prefix {real : Type} [SailReal real]
    {w : BitVec 32} {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn w)
    (matched : MatchesChipFull gb10 s.regs)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (aligned : s.regs._PC.toNat % 4 = 0) (view : fetchWord? s s.regs._PC = some w)
    (hit : w &&& st1bBr.mask = st1bBr.value) {ex : exception} (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .error (.User ex) z) :
    EventsPrefix sX z ∧ (dataVATraceV3 (eventDelta sX z) = [] ∨
      ∃ x : Fields, encode x = w ∧ (x.rm == 31#5) = false ∧
      let vl := (lengthAt s.regs).toNat
      let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
      let addr := address (Bytes.base x.rn s.regs,offset x.rm s.regs)
      ∃ (done : List Nat) (i : Nat) (rest : List Nat),
        ((List.range' 0 (lanes x vl)).filter fun i : Nat => Mask.active m (width x) i) = done ++ i :: rest ∧
        dataVATraceV3 (eventDelta sX z) =
          done.map (fun j : Nat => (some (addr (Int.ofNat j)).toNat,1,true))) := by
  let p : Pattern model := ⟨st1bBrKey,st1bBr⟩
  have hp : p ∈ patterns := by simp [patterns,p]
  obtain ⟨q,eq,_,sel,_⟩ := sve_fetch_query w p hp hit
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have ready := sve_fetch_ready st1bBr (by decide +kernel) rfl H reach
  have mt := sve_fetch_match H reach matched
  have latch := inv.1.1.2.1.2
  obtain ⟨⟨pa,update,hTr,hMem⟩,gx,px,_⟩ := sve_stage_one_entry H reach aligned view
  have active := (sve_selected_word q st1bBr hp sel ready).1
  obtain ⟨x,word⟩ := encode_onto q.word active.2
  rw [← eq,← word] at ran
  have encAt (u : State) (hr : u.regs = Register.SEE.set st1bBr.seeIndex sX.regs) :
      ThisInstrA64 u.regs := by rw [hr]; exact thisInstrA64_iff.2 (thisInstrA64_iff.1 latch)
  rcases sve_decoder_error_events st1bBr (encode x) sX ready phase latch mt
    (k := finish x) (invalid := x.rm == 31#5) (binding x) (decode_eq x) ram access inv
    (fun _ y hy my py => st1bBr_finish_taken x _ y (by rw [hy]; exact ready.aarch64)
      py (encAt y hy) (by rw [hy]; exact mt) ram access inv hy my) z ran with
    ⟨pre,_,empty⟩ | ⟨valid,u,hr,hm,he,ph,bad⟩
  · exact ⟨pre,.inl empty⟩
  obtain ⟨pre,result⟩ := st1bBr_finish_error_prefix x _ u (by rw [hr]; exact ready.aarch64) ph
    (by rw [hr]; exact mt) ram access inv hr hm H reach host
    (by rw [hMem]; exact sve_fetch_update_wb H wb _ _ hTr) z bad
  have delta : eventDelta u z = eventDelta sX z := by unfold eventDelta; rw [he]
  rw [delta,SveFetchExample.length_frame H reach] at result
  refine ⟨(EventsPrefix.of_eq he).trans pre,?_⟩
  rcases result with silent | fault
  · exact .inl silent
  have sp := SveFetchExample.setup_field (fun r => r.SP_EL0)
    ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) H reach
  have gu : u.regs.gpr = s.regs.gpr := by rw [hr]; exact gx
  have pu : u.regs._P = s.regs._P := by rw [hr]; exact px
  have su : u.regs.SP_EL0 = s.regs.SP_EL0 := by rw [hr]; exact sp
  refine .inr ⟨x,word.trans eq,valid,?_⟩
  simpa only [pValue,Bytes.base,offset,gu,pu,su] using fault

end IsaWitness.Chip.GB10
end
