/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveLateFinishEvents
public import IsaWitness.Chip.GB10.SveStageOneFrame
public import IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.Forms.Sve.St1bBi.Binding
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Fields
import all IsaWitness.Std.Forms.Sve.St1bBi.Decode
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Chip.GB10.SveDecodeOk

import all IsaWitness.Chip.GB10.SveLateCfg
import all IsaWitness.Chip.GB10.SveLateWriteTrace
import all IsaWitness.Chip.GB10.SveLateWB
import all IsaWitness.Chip.GB10.SveLateMapping
import all IsaWitness.Chip.GB10.SveWordImage
import all IsaWitness.Chip.GB10.SveWalkFrame
import all IsaWitness.Chip.GB10.SveStageOneEntry
import all IsaWitness.Chip.GB10.SveFetchMatch
import all IsaWitness.Chip.GB10.St1bRegistryStore
import all IsaWitness.Chip.GB10.St1bRegistryGate
import all IsaWitness.Chip.GB10.St1bBiSparseReads
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
public import IsaWitness.Chip.GB10.SveNextStoreTerminal
public import IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryInv
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.SveCrossFaultSat
import all IsaWitness.Chip.GB10.WBMapSat
import all IsaWitness.Chip.GB10.SveCrossMapping
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Chip.GB10.SveStoreFaultSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.Sve.S3TransferTrace
import all IsaWitness.Std.Cycle.Proof.Sve.S3BytePremises
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Arch.Memory.Defs.StoreStmt
import all IsaWitness.Std.Kit.Translate.Internal.View
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Arch.Fetch.FetchReadAgree
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome

import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.Forms.Sve.Bytes
set_option exponentiation.threshold 2048
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

/-- The sparse store reaches its actual continuation. A taken exception
from that continuation propagates through DecodeExecute unchanged. -/
private theorem st1b_late_decode_events {real : Type} [SailReal real]
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn 0xe400e000#32)
    (init : s.regs = Ld1bRegistry.regsAt 0x25 4094 (-1) (some 0xab) CntbRegistry.start.regs) :
    ∃ u : State, u.regs = Register.SEE.set st1bBi.seeIndex sX.regs ∧ u.mem = sX.mem ∧ u.events = sX.events ∧
      (__DecodeA64 (real := real) sX.regs._PC.toNat 0xe400e000#32 : SailM Unit) sX =
        (finish ⟨0,0,0,0,0⟩ 128).run u ∧
      ∀ z, (finish ⟨0,0,0,0,0⟩ 128).run u = .error (.User (.Error_ExceptionTaken ())) z →
        (__DecodeExecute (real := real) .__A64 0xe400e000#32 : SailM Unit) sX =
          .error (.User (.Error_ExceptionTaken ())) z := by
  let x : Fields := ⟨0,0,0,0,0⟩
  have enc : encode x = 0xe400e000#32 := by change encode ⟨0,0,0,0,0⟩ = _; decide +kernel
  obtain ⟨u,ur,um,ue,route⟩ := sve_late_finish_events H reach init st1bBi.seeIndex (finish x)
  have dec : (__DecodeA64 (real := real) sX.regs._PC.toNat 0xe400e000#32 : SailM Unit) sX =
      (finish x 128).run u := by
    have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
    let entry : State := {sX with regs := Register.SEE.set st1bBi.seeIndex sX.regs}
    have on := (sve_late_gates H reach init).2.2.2.2.2.2.2.2.2.2.1
    rw [← enc,(binding x).dispatch real _ sX (decide_eq_true ready.seeLt)]
    exact (decode_eq x entry true ⟨ready.el0,ready.aarch64,ready.noAArch32Above,ready.aa64el0,
      ready.securityEncoding,ready.implementationParameters⟩ on).trans route
  refine ⟨u,ur,um,ue,dec,?_⟩
  intro z bad
  have mem : Mem.Store.MemPremises s := by cases H.tr <;> assumption
  have phase := (sve_fetch_frame H reach mem).1
  have clean : NoSee ((__DecodeA64 (real := real) sX.regs._PC.toNat 0xe400e000#32 : SailM Unit) sX) := by
    rw [dec.trans bad]
    trivial
  exact (decodeExecute_eq_of_noSee _ _ ((cycleExecReady_iff sX).1 phase).1.off clean).trans (dec.trans bad)

end IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Cycle IsaWitness.Std.Leak
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
open IsaWitness.Std.UserView IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open IsaWitness.Std.Leak.Sve IsaWitness.Std.Forms.Sve.Bytes

open RegistryV2.Sve Forms.Sve.St1bBi Exception.SvcDecode UserView.Decode
set_option exponentiation.threshold 2048

private theorem st1b_late_taken_trace {real : Type} [SailReal real]
    {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn 0xe400e000#32)
    (init : s.regs = Ld1bRegistry.regsAt 0x25 4094 (-1) (some 0xab) CntbRegistry.start.regs)
    (matched : MatchesChipFull gb10 s.regs) (pc : s.regs._PC = 0#64)
    (view : fetchWord? s s.regs._PC = some 0xe400e000#32)
    (same : sX.mem = s.mem) (image : s.mem = (SveWordExample.st 0xe400e000#32).mem) :
    ∃ z, (__DecodeExecute (real := real) .__A64 0xe400e000#32 : SailM Unit) sX =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      CycleEpilogueReady z ∧ BttNotReset z.regs ∧
      s.mem.get? 0x20ffe = some 0#8 ∧ z.mem = s.mem.insert 0x20ffe 0xab#8 ∧
      z.mem.get? 0x20ffe = some 0xab#8 ∧
      (∃ d : AccessDescriptor, d.acctype = .AccessType_SVE ∧ d.write = true ∧ d.read = false ∧
        SveAbortTrace 4096#64 d (Register.SEE.set st1bBi.seeIndex sX.regs) z) ∧
      EventsPrefix sX z ∧ dataVATraceV3 (eventDelta sX z) = [(some 4094,1,true)] := by
  obtain ⟨t,tr,tm,te,_,prop⟩ := st1b_late_decode_events (real := real) H reach init
  obtain ⟨_,g,p,z⟩ := sve_stage_one_entry H reach (by rw [pc]; rfl) view
  obtain ⟨ptr,pm,src⟩ := st1bBi_sparse_reads 0x25 4094 0xab CntbRegistry.start.regs
  have hp : pValue (pg St1bRegistry.fields) 16 t.regs = 0x25#16 := by
    rw [tr]
    change pValue _ _ sX.regs = _
    unfold pValue
    rw [p,init]
    exact pm
  have hx : base St1bRegistry.fields.rn t.regs = 4094#64 := by
    rw [tr]
    change (sX.regs.gpr[0]?).getD 0 = _
    rw [g,init]
    exact ptr
  have hz : zValue (zt St1bRegistry.fields) 128 t.regs = 0xab#128 := by
    rw [tr]
    change zValue _ _ sX.regs = _
    unfold zValue
    rw [z,init]
    exact src
  obtain ⟨u,d,ur,um,ue,hq,go⟩ := St1bRegistry.finish_to_store t hp hx hz
  have hr := ur.trans tr
  have hm := um.trans tm
  have cfg := sve_late_cfg H reach init hr
  have im := (hm.trans same).trans image
  have wb := SveLate.wb (word := 0xe400e000#32) cfg im
  have phys : memOf u = memOf (SveWordExample.st 0xe400e000#32) := by unfold memOf; rw [im]
  have hc : cfgAt u 4094#64 = some wCfg := (cfg _).trans ((CntbRegistry.same_cfg _).trans
    ((UserView.cfgAt_sameVARange s1 4094#64 0#64 (by decide)).trans cfg_eq))
  have mem : MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have live := Decode.cycleExecReady_sameRegs (t := u) hr (cycleExecReady_see sX st1bBi.seeIndex phase)
  obtain ⟨back,mp,iv⟩ := sve_walk_frame ram access inv hr hm live
  have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
  obtain ⟨y,bad,ep,btt,old,put,kept,trace,pre,ev⟩ := sve_late_write_trace cfg wb hc
    (by rw [phys]; exact SveLate.wrMapped) (by rw [phys]; exact SveLate.wrMissing)
    (by rw [im]; exact SveLate.zeroBefore) (by rw [hr]; exact ready.aarch64)
    back mp iv hq (address 0 16 4094#64) (by decide) (by decide) live
    (by rw [hr]; exact inv.1.1.2.1.2) (by rw [hr]; exact sve_fetch_match H reach matched)
  rw [hm,same] at old put
  rw [hr] at trace
  have events := ue.trans te
  unfold EventsPrefix at pre
  unfold eventDelta at ev
  rw [events] at pre ev
  exact ⟨y,prop y (go.trans bad),ep,btt,old,put,kept,⟨d,hq.2.1,hq.2.2.1,hq.2.2.2.1,trace⟩,pre,ev⟩

end IsaWitness.Chip.GB10
