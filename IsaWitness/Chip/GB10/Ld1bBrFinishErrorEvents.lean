/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bBrErrorEventsDefs
public import IsaWitness.Chip.GB10.SveWalkWB
public import IsaWitness.Chip.GB10.SveSpEvents
public import IsaWitness.Chip.GB10.SveDecoderErrorEvents
public import IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
public import IsaWitness.Chip.GB10.Ld1bPrefixFault
import all IsaWitness.Chip.GB10.Ld1bBrFinishTaken
public import IsaWitness.Chip.GB10.SveBaseProfile
public import IsaWitness.Chip.GB10.Ld1bWalkProfile
public import IsaWitness.Chip.GB10.SveWalkFrame
import all IsaWitness.Chip.GB10.S3StraddleSat
import all IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
public import IsaWitness.Chip.GB10.Ld1bBrGate
public import IsaWitness.Chip.GB10.Ld1bBrDecodeOutcome
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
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

import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Chip.GB10.SveMemoryFinishError
import all IsaWitness.Std.Base.Readiness
public import IsaWitness.Chip.GB10.SveMemoryLevel
public import IsaWitness.Chip.GB10.Ld1bBrFinishTaken
import IsaWitness.Std.Forms.Sve.Ld1bBr.Binding
import IsaWitness.Std.Forms.Sve.Ld1bBr.Decode
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public import IsaWitness.Chip.GB10.Ld1bBrEntryRelease
import IsaWitness.Std.Forms.Sve.Ld1bBr.Encode
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
public import IsaWitness.Chip.GB10.SveBaseMemory
public import IsaWitness.Chip.GB10.SveDecoderErrorCut
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBr
open IsaWitness.Std.Forms.Sve.Bytes IsaWitness.Std.SimdLength IsaWitness.Std.SimdAccess
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Chip.GB10.Ld1bBrRegistry
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
open IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.Leak.Sve

open Leak

public theorem silent_error_events {s z : State} (vl : Nat)
    (pre : EventsPrefix s z) (empty : dataVATraceV3 (eventDelta s z) = []) :
    ErrorEvents vl s z := by
  unfold ErrorEvents
  simp [pre,empty]

public theorem finish_error_events (x : Fields) (vl : Nat) {s t : State}
    (ha : s.regs.PSTATE.nRW = 0#1) (matched : MatchesChipFull gb10 s.regs)
    (ram : DataMemoryBacked s) (mem : Mem.Store.MemPremises s) (inv : ExecInvW [] s s)
    (host : Translate.runVal (TranslationRegime EL0) s = some .Regime_EL20) (wb : WBMap s)
    (he : t.events = s.events)
    (hr : t.regs = Register.SEE.set RegistryV2.Sve.ld1bBr.seeIndex s.regs) (hm : t.mem = s.mem) (live : CycleExecReady t)
    (z : State) (ran : (finish x vl).run t = .error (.User (.Error_ExceptionTaken ())) z) :
    ErrorEvents vl s z := by
  let n := Sail.Int.toNatChecked (Int.ediv vl 8)
  let mask := pValue (pg x) n t.regs
  obtain ⟨u,acc,data,init,ur,um,ue,⟨seed,desc⟩,orig,go⟩ := finish_descriptor vl x t mask rfl
  have matchedU : MatchesChipFull gb10 u.regs := by rw [ur,hr]; exact matched
  rcases sve_base_events _ _ _ _ u
    (Decode.cycleExecReady_sameRegs ur live) matchedU (go.symm.trans ran) with saved | ⟨v,vr,vm,ve,bad⟩
  · have eq := saved.trans (ue.trans he)
    exact silent_error_events vl (EventsPrefix.of_eq eq) (noDataV3_of_events_eq eq).2.2
  have regs := vr.trans ur
  obtain ⟨backed,ctrl,frame⟩ := sve_walk_frame ram mem inv (regs.trans hr)
    (vm.trans (um.trans hm)) (Decode.cycleExecReady_sameRegs regs live)
  have hq : SveByteReadQ v 1 acc := by
    rw [desc,← vr]
    exact sveByteReadQ_accSVEV2 v false true true seed
  have resultAt (a : BitVec 64 × BitVec 64)
      (err : (transfer x mask init data acc a).run v = .error (.User (.Error_ExceptionTaken ())) z) : ErrorEvents vl s z := by
    obtain ⟨hv,wv⟩ := sve_walk_wb ram (regs.trans hr) (vm.trans (um.trans hm)) host wb
    obtain ⟨_,pre,done,i,rest,_,splitAt,_,_,_,tr⟩ :=
      load_fault_trace mask (zt x) data init n (address a) witFp
        (by rw [regs,hr]; exact ha) backed ctrl hv wv frame hq err
    have ev := ve.trans (ue.trans he)
    have eq : eventDelta s z = eventDelta v z := by unfold eventDelta; rw [ev]
    refine ⟨(EventsPrefix.of_eq ev).trans pre,?_,?_⟩
    · rw [eq,tr,List.length_map]
      have bound := List.length_filter_le (fun j : Nat => Mask.active mask 8 j) (List.range' 0 n)
      rw [splitAt,List.length_append,List.length_cons,List.length_range'] at bound
      exact Nat.le_trans (Nat.le_add_right _ _) bound
    · rw [eq,tr]
      intro row h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      exact ⟨_,rfl⟩
  split at bad
  · exact resultAt (base x.rn v.regs,offset x.rm v.regs) bad
  · exact resultAt orig bad

end IsaWitness.Chip.GB10.Ld1bBrRegistry
