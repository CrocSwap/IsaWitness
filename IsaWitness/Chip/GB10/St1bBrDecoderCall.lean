/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Std.Forms.Sve.St1bBr.Access
import IsaWitness.Chip.GB10.St1bInactiveWalk
public import IsaWitness.Chip.GB10.SveAbortTrace
import IsaWitness.Chip.GB10.St1bWalkTrace
public import IsaWitness.Chip.GB10.SveSpEvents
public import IsaWitness.Chip.GB10.SveWalkControls
import all IsaWitness.Chip.GB10.S3StraddleSat
public import IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import IsaWitness.Std.Cycle.Proof.FetchNoDataV3
public import IsaWitness.Chip.GB10.St1bWalkProfile
public import IsaWitness.Chip.GB10.SveWalkFrame
public import IsaWitness.Chip.GB10.SveBaseProfile
import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Chip.GB10.SveActiveBase
public import IsaWitness.Std.Forms.Sve.St1bBr.Body
import IsaWitness.Chip.GB10.St1bBrGate
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.Bytes.ReadRun
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Kit.Memory.Internal.AccDescSVEAll
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Base.Draw
public import IsaWitness.Chip.GB10.St1bBrInitialEvents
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
public import IsaWitness.Chip.GB10.St1bBrEntryRelease
import IsaWitness.Std.Forms.Sve.St1bBr.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
public import IsaWitness.Chip.GB10.St1bBrEventBound
public import IsaWitness.Chip.GB10.SveObservedEvents
public import IsaWitness.Chip.GB10.SveInterruptEvents
public import IsaWitness.Chip.GB10.SveWordIff
public import IsaWitness.Chip.GB10.SveGb10Length
import all IsaWitness.Std.Forms.Sve.St1bBr.Encode

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBr
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
namespace IsaWitness.Chip.GB10
open UserView UserView.Decode Cycle Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000


open Leak.Sve Leak
private theorem finish_call (x : Fields) (vl : Nat) (s : State)
    (ha : s.regs.PSTATE.nRW = 0#1) (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs)
    {s0 : State} {see : Int} (ram : DataMemoryBacked s0) (mem : Mem.Store.MemPremises s0) (inv : ExecInvW [] s0 s0)
    (hr : s.regs = Register.SEE.set see s0.regs) (hm : s.mem = s0.mem)
    {start sF : State} {c : Translate.Cfg} {a : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : SveFetchHyp start c a) (reach : ReachExec start sF s0 drawn w)
    (host : Translate.runVal (TranslationRegime EL0) start = some .Regime_EL20)
    (wb : WBMap {start with mem := s0.mem})
    {ex : exception} (z : State) (ran : (finish x vl).run s = .error (.User ex) z)
    : EventsPrefix s z ∧
    (dataVATraceV3 (eventDelta s z) = [] ∨
      let m := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
      let addr := address (Bytes.base x.rn s.regs,offset x.rm s.regs)
      ∃ (done : List Nat) (i : Nat) (rest : List Nat),
        ((List.range' 0 (lanes x vl)).filter fun i : Nat => Mask.active m (width x) i) = done ++ i :: rest ∧
        dataVATraceV3 (eventDelta s z) =
          done.map (fun j : Nat => (some (addr (Int.ofNat j)).toNat,1,true)) ∧
        ex = .Error_ExceptionTaken () ∧ ∃ (u : State) (acc : AccessDescriptor) (byte : BitVec 8),
          Mem_set (addr (Int.ofNat i)) 1 acc byte u = .error (.User ex) z) := by
  let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  let t := bumpState 6550 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let i := bumpState 6551 r
  let d := bumpState 6552 i
  let a := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have dr : d.regs = s.regs := BtiStep.bumpsState_regs ks t
  have ar : a.regs = d.regs := BtiStep.bumpsState_regs _ _
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 6550 s) t
  obtain ⟨off,hf⟩ := undef_pure (.bits 64) trivial (nextLabel 6551 r) i
  obtain ⟨init,hi⟩ := undef_pure (.bits vl) trivial (nextLabel 6552 i) d
  let acc := Mem.accSVEV2 .MemOp_STORE false true true (Mem.adDraw d) d.regs
  let fetch := Prog.peek (base x.rn) fun ptr => .peek (offset x.rm) fun v =>
    readSized (zValue (zt x) vl) (transfer x mask acc (ptr,v))
  let idle := transfer x mask acc (orig,off) init
  have ur := ar.trans dr
  have ms := St1bBrRegistry.bumps_mem ks t
  have mu := St1bBrRegistry.bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  have cut : (finish x vl).run s = (selectBase x.rn (Mask.anyActive mask (width x)) idle fetch).run a := by
    have hm : pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) t.regs = mask := rfl
    unfold finish
    rw [Prog.run_choose,ho]
    change (readSized (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8))) (fun v => .choose 6551 (.bits 64)
      (fun j => .choose 6552 (.bits vl) (fun k => access x v k orig j)))).run t = _
    rw [Bytes.readSized_run,hm,Prog.run_choose]
    simp only [i, r, ks] at hf
    rw [hf]
    change (Prog.choose 6552 (.bits vl) _).run i = _
    rw [Prog.run_choose,hi]
    change (access x mask init orig off).run d = _
    rw [access, Mem.accSVEProgV2_run]
  rcases sve_base_events _ _ _ _ a
    (Decode.cycleExecReady_sameRegs ur phase) (ur.symm ▸ matched) (cut.symm.trans ran) with saved | ⟨v,vr,vm,ve,err⟩
  · obtain ⟨pre,_,empty⟩ := noDataV3_of_events_eq (s := s) (t := z) (saved.trans (mu.2.trans ms.2))
    exact ⟨pre,.inl empty⟩
  have same := vr.trans ur
  have memory := vm.trans (mu.1.trans ms.1)
  have events : v.events = s.events := ve.trans (mu.2.trans ms.2)
  cases active : Mask.anyActive mask (width x)
  · rw [active,ite_eq_right (by decide : ¬ false = true)] at err
    have idleEq : idle = .done := sve_inactive_store mask init _ _ acc (width_valid x) active
    rw [idleEq] at err
    cases err
  · rw [active,ite_eq_left rfl] at err
    unfold fetch at err
    rw [Prog.run_peek,Prog.run_peek,Bytes.readSized_run] at err
    let y := BtiStep.bumpsState (lengthSites (streaming v.regs) v.regs) v
    have yr : y.regs = s.regs := (BtiStep.bumpsState_regs _ v).trans same
    have ym : y.mem = s.mem := (St1bBrRegistry.bumps_mem _ v).1.trans memory
    obtain ⟨yb,yM,yi⟩ := sve_walk_frame ram mem inv (yr.trans hr) (ym.trans hm) (Decode.cycleExecReady_sameRegs yr phase)
    have hq : SveByteWriteQ y 1 acc := by
      unfold acc
      rw [show d.regs = y.regs from dr.trans yr.symm]
      exact sveByteWriteQ_accSVEV2 y false true true (Mem.adDraw d)
    rw [show Bytes.base x.rn v.regs = Bytes.base x.rn s.regs by rw [same],
      show offset x.rm v.regs = offset x.rm s.regs by rw [same],
      show zValue (zt x) vl v.regs = zValue (zt x) vl s.regs by rw [same]] at err
    have ye : y.events = s.events := (St1bBrRegistry.bumps_mem _ v).2.trans events
    obtain ⟨hostY,wbY⟩ := sve_walk_controls H reach (yr.trans hr) host (by rw [ym,hm]; exact wb)
    obtain ⟨kind,pre,done,i,rest,u,cut,_,_,call,trace⟩ :=
      store_fault_trace mask _ (width x) (lanes x vl) _
        S3StraddleSat.witFp (by rw [yr]; exact ha) yb yM hostY wbY yi hq err
    have delta : eventDelta y z = eventDelta s z := by unfold eventDelta; rw [ye]
    rw [delta] at trace
    cases kind
    exact ⟨(EventsPrefix.of_eq ye).trans pre,.inr ⟨done,i,rest,cut,trace,rfl,u,acc,_,call⟩⟩


open RegistryV2 RegistryV2.Sve IsaWitness.Std.Exception.SvcDecode
public theorem gb10_st1bBr_decoder_call {real : Type} [SailReal real]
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
          done.map (fun j : Nat => (some (addr (Int.ofNat j)).toNat,1,true)) ∧
        ex = .Error_ExceptionTaken () ∧ ∃ (u : State) (acc : AccessDescriptor) (byte : BitVec 8),
          Mem_set (addr (Int.ofNat i)) 1 acc byte u = .error (.User ex) z) := by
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
  obtain ⟨pre,result⟩ := finish_call x _ u (by rw [hr]; exact ready.aarch64) ph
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
