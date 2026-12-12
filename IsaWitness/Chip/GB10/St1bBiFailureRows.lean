/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveWalkWB
public import IsaWitness.Chip.GB10.SveGb10Length
public import IsaWitness.Std.Cycle.Proof.FetchNoDataV3
public import IsaWitness.Chip.GB10.SveAbortTrace
import IsaWitness.Chip.GB10.St1bWalkTrace
public import IsaWitness.Chip.GB10.SveSpEvents
public import IsaWitness.Chip.GB10.SveWalkControls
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
public theorem st1bBi_finish_error_rows (x : Fields) (vl : Nat) (s : State)
    (ha : s.regs.PSTATE.nRW = 0#1) (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs)
    {s0 : State} {see : Int} (ram : DataMemoryBacked s0) (mem : Mem.Store.MemPremises s0) (inv : ExecInvW [] s0 s0)
    (hr : s.regs = Register.SEE.set see s0.regs) (hm : s.mem = s0.mem)
    (host : Translate.runVal (TranslationRegime EL0) s0 = some .Regime_EL20)
    (wb : WBMap s0)
    {ex : exception} (z : State) (ran : (finish x vl).run s = .error (.User ex) z)
    : EventsPrefix s z ∧ (dataVATraceV3 (eventDelta s z)).length < (lanes x vl) + 1 ∧
      ∀ row ∈ dataVATraceV3 (eventDelta s z), ∃ va, row = (some va,1,true) := by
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
    exact ⟨pre,by rw [empty]; simp,by rw [empty]; simp⟩
  have same := vr.trans ur
  have memory : v.mem = s.mem := vm.trans (mu.1.trans ms.1)
  have events : v.events = s.events := ve.trans (mu.2.trans ms.2)
  have walk (y : State) (yr : y.regs = s.regs) (ym : y.mem = s.mem) (ye : y.events = s.events)
      (b : BitVec 64) (src : BitVec vl) (bad : (transfer x mask acc b src).run y = .error (.User ex) z) :
      EventsPrefix s z ∧ (dataVATraceV3 (eventDelta s z)).length < (lanes x vl) + 1 ∧
      ∀ row ∈ dataVATraceV3 (eventDelta s z), ∃ va, row = (some va,1,true) := by
    obtain ⟨yb,yM,yi⟩ := sve_walk_frame ram mem inv (yr.trans hr) (ym.trans hm) (Decode.cycleExecReady_sameRegs yr phase)
    have hq := sveByteWriteQ_accSVEV2 y false true (x.rn.toNat != 31) (Mem.adDraw d)
    have eq : d.regs = y.regs := dr.trans yr.symm
    unfold transfer acc at bad
    rw [eq] at bad
    obtain ⟨hostY,wbY⟩ := sve_walk_wb ram (yr.trans hr) (ym.trans hm) host wb
    have trace := store_fault_trace mask src (width x) (lanes x vl) (address x.imm4.toInt (lanes x vl) b)
      S3StraddleSat.witFp (by rw [yr]; exact ha) yb yM hostY wbY yi hq bad
    obtain ⟨_,pre,done,j,rest,_,cutAt,_,_,_,rows⟩ := trace
    have delta : eventDelta s z = eventDelta y z := by unfold eventDelta; rw [ye]
    refine ⟨(EventsPrefix.of_eq ye).trans pre,?_,?_⟩
    · rw [delta,rows,List.length_map]
      have bound := List.length_filter_le (fun j : Nat => Mask.active mask (width x) j) (List.range' 0 (lanes x vl))
      rw [cutAt,List.length_append,List.length_cons,List.length_range'] at bound
      exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) bound)
    · rw [delta,rows]
      intro row hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      exact ⟨_,rfl⟩
  split at err
  · unfold fetch at err
    rw [Prog.run_peek,Bytes.readSized_run] at err
    exact walk _ ((BtiStep.bumpsState_regs _ v).trans same)
      ((St1bBrRegistry.bumps_mem _ v).1.trans memory) ((St1bBrRegistry.bumps_mem _ v).2.trans events) _ _ err
  · exact walk v same memory events orig init err

end IsaWitness.Chip.GB10
