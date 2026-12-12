/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.St1bBiFinishAbortMemory
import IsaWitness.Std.Forms.Sve.St1bBi.Access
public import IsaWitness.Chip.GB10.SveWalkWB
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Std.Cycle.Proof.FetchNoDataV3
public import IsaWitness.Chip.GB10.SveAbortTrace
import IsaWitness.Chip.GB10.St1bWalkTrace
public import IsaWitness.Chip.GB10.SveSpEvents

import all IsaWitness.Chip.GB10.S3StraddleSat
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Chip.GB10.SveMemoryFinishError
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Chip.GB10.St1bBiFinishLevel
public import IsaWitness.Chip.GB10.SveMemoryLevel
public import IsaWitness.Chip.GB10.St1bBiFinishLevel
import all IsaWitness.Std.Forms.Sve.St1bBi.Encode
public import IsaWitness.Chip.GB10.St1bBiFinishTaken
import IsaWitness.Std.Forms.Sve.St1bBi.Decode
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public import IsaWitness.Chip.GB10.St1bBiEntryRelease
import IsaWitness.Std.Forms.Sve.St1bBi.Binding
public import IsaWitness.Chip.GB10.St1bByteLevel
import all IsaWitness.Chip.GB10.St1bCompletedPost
import all IsaWitness.Chip.GB10.SveCntdTerminal
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Model.UserView.LocAlg
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
public import IsaWitness.Chip.GB10.St1bWalkProfile
public import IsaWitness.Chip.GB10.SveWalkFrame
public import IsaWitness.Chip.GB10.SveBaseProfile
import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Chip.GB10.SveActiveBase
public import IsaWitness.Std.Forms.Sve.St1bBi.Body
import IsaWitness.Chip.GB10.St1bBrGate
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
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

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
namespace IsaWitness.Chip.GB10
open UserView UserView.Decode Cycle Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000


open Leak.Sve Leak
public theorem st1bBi_finish_error_prefix (x : Fields) (vl : Nat) (s : State)
    (ha : s.regs.PSTATE.nRW = 0#1) (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs)
    {s0 : State} {see : Int} (ram : DataMemoryBacked s0) (mem : Mem.Store.MemPremises s0) (inv : ExecInvW [] s0 s0)
    (hr : s.regs = Register.SEE.set see s0.regs) (hm : s.mem = s0.mem)
    (host : Translate.runVal (TranslationRegime EL0) s0 = some .Regime_EL20)
    (wb : WBMap s0)
    {ex : exception} (z : State) (ran : (finish x vl).run s = .error (.User ex) z)
    : EventsPrefix s z ∧
      let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
      let addr := address x.imm4.toInt (lanes x vl) (Bytes.base x.rn s.regs)
      dataVATraceV3 (eventDelta s z) = [] ∨
        ex = .Error_ExceptionTaken () ∧
        ∃ (done : List Nat) (i : Nat) (rest : List Nat) (u : State) (d : AccessDescriptor),
          ((List.range' 0 (lanes x vl)).filter fun j : Nat => Mask.active mask (width x) j) = done ++ i :: rest ∧
          dataVATraceV3 (eventDelta s z) = done.map (fun j : Nat => (some (addr j).toNat,1,true)) ∧
          Mem_set (addr i) 1 d (lowByte (zValue (zt x) vl s.regs) (width x) i) u = .error (.User ex) z := by
  let mask := pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8)) s.regs
  let t := bumpState 6698 s
  let ks := lengthSites (streaming t.regs) t.regs
  let r := BtiStep.bumpsState ks t
  let d := bumpState 6699 r
  let u := skipState (Mem.accVectorSites d.regs) (bumpState 769 d)
  have ms := St1bBrRegistry.bumps_mem ks t
  have mu := St1bBrRegistry.bumps_mem (Mem.accVectorSites d.regs) (bumpState 769 d)
  have dr : d.regs = s.regs := BtiStep.bumpsState_regs ks t
  have ur : u.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans dr
  obtain ⟨orig,ho⟩ := undef_pure (.bits 64) trivial (nextLabel 6698 s) t
  obtain ⟨init,hi⟩ := undef_pure (.bits vl) trivial (nextLabel 6699 r) d
  let acc := Mem.accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) (Mem.adDraw d) d.regs
  let idle := transfer x mask acc orig init
  let fetch := Prog.peek (Bytes.base x.rn) fun ptr => readSized (zValue (zt x) vl) (transfer x mask acc ptr)
  have cut : (finish x vl).run s = (selectBase x.rn (Mask.anyActive mask (width x)) idle fetch).run u := by
    have pm : pValue (pg x) _ t.regs = mask := rfl
    unfold finish
    rw [Prog.run_choose,ho]
    change (readSized (pValue (pg x) (Sail.Int.toNatChecked (Int.ediv vl 8))) (fun m => .choose 6699 (.bits vl)
      (fun j => access x m j orig))).run t = _
    rw [Bytes.readSized_run,pm,Prog.run_choose]
    simp only [d, r, ks] at hi
    rw [hi]
    change (access x mask init orig).run d = _
    rw [access,Mem.accSVEProgV2_run]
    <;> rfl
  rcases sve_base_events x.rn (Mask.anyActive mask (width x)) idle fetch u
    (Decode.cycleExecReady_sameRegs ur phase) (ur.symm ▸ matched) (cut.symm.trans ran) with
    saved | ⟨v,vr,vm,ve,err⟩
  · obtain ⟨pre,_,empty⟩ := noDataV3_of_events_eq (s := s) (saved.trans (mu.2.trans ms.2))
    exact ⟨pre,.inl empty⟩
  have same := vr.trans ur
  have memory : v.mem = s.mem := vm.trans (mu.1.trans ms.1)
  have events : v.events = s.events := ve.trans (mu.2.trans ms.2)
  cases active : Mask.anyActive mask (width x)
  · rw [active,ite_eq_right (by decide : ¬ false = true)] at err
    have idleEq : idle = .done := sve_inactive_store mask init _ _ acc (width_valid x) active
    rw [idleEq] at err
    cases err
  · rw [active,ite_eq_left rfl] at err
    unfold fetch at err
    rw [Prog.run_peek,Bytes.readSized_run] at err
    let y := BtiStep.bumpsState (lengthSites (streaming v.regs) v.regs) v
    have yr : y.regs = s.regs := (BtiStep.bumpsState_regs _ v).trans same
    have ym : y.mem = s.mem := (St1bBrRegistry.bumps_mem _ v).1.trans memory
    obtain ⟨yb,yM,yi⟩ := sve_walk_frame ram mem inv (yr.trans hr) (ym.trans hm) (Decode.cycleExecReady_sameRegs yr phase)
    have hq : SveByteWriteQ y 1 acc := by
      unfold acc
      rw [show d.regs = y.regs from dr.trans yr.symm]
      exact sveByteWriteQ_accSVEV2 y _ _ _ _
    rw [show Bytes.base x.rn v.regs = Bytes.base x.rn s.regs by rw [same],
      show zValue (zt x) vl v.regs = zValue (zt x) vl s.regs by rw [same]] at err
    have ye : y.events = s.events := (St1bBrRegistry.bumps_mem _ v).2.trans events
    obtain ⟨hv,wv⟩ := sve_walk_wb ram (yr.trans hr) (ym.trans hm) host wb
    obtain ⟨tk,pre,done,j,rest,cutState,splitAt,_,_,failed,tr⟩ :=
      store_fault_trace mask (zValue (zt x) vl s.regs) (width x) (lanes x vl)
        (address x.imm4.toInt (lanes x vl) (Bytes.base x.rn s.regs))
        S3StraddleSat.witFp (by rw [yr]; exact ha) yb yM hv wv yi hq err
    have delta : eventDelta s z = eventDelta y z := by unfold eventDelta; rw [ye]
    cases tk
    exact ⟨(EventsPrefix.of_eq ye).trans pre,.inr ⟨rfl,done,j,rest,cutState,acc,splitAt,
      by rw [delta]; exact tr,failed⟩⟩
end IsaWitness.Chip.GB10
