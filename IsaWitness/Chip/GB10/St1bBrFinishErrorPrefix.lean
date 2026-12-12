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

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBr
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
namespace IsaWitness.Chip.GB10
open UserView UserView.Decode Cycle Cycle.Proof
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000


open Leak.Sve Leak
public theorem st1bBr_finish_error_prefix (x : Fields) (vl : Nat) (s : State)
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
          done.map (fun j : Nat => (some (addr (Int.ofNat j)).toNat,1,true))) := by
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
    obtain ⟨_,pre,done,i,rest,_,cut,_,_,_,trace⟩ :=
      store_fault_trace mask _ (width x) (lanes x vl) _
        S3StraddleSat.witFp (by rw [yr]; exact ha) yb yM hostY wbY yi hq err
    have delta : eventDelta y z = eventDelta s z := by unfold eventDelta; rw [ye]
    rw [delta] at trace
    exact ⟨(EventsPrefix.of_eq ye).trans pre,.inr ⟨done,i,rest,cut,trace⟩⟩

end IsaWitness.Chip.GB10
