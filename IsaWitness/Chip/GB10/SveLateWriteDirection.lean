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
import all IsaWitness.Chip.GB10.St1bLateTakenTrace
import all IsaWitness.Chip.GB10.SveLateWriteEsr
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

private theorem sve_late_write_direction {real : Type} [SailReal real]
    {s sF sX z : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn 0xe400e000#32)
    (init : s.regs = Ld1bRegistry.regsAt 0x25 4094 (-1) (some 0xab) CntbRegistry.start.regs)
    (matched : MatchesChipFull gb10 s.regs) (pc : s.regs._PC = 0#64)
    (view : fetchWord? s s.regs._PC = some 0xe400e000#32)
    (same : sX.mem = s.mem) (image : s.mem = (SveWordExample.st 0xe400e000#32).mem)
    (dec : (__DecodeExecute (real := real) .__A64 0xe400e000#32 : SailM Unit) sX =
      .error (.User (.Error_ExceptionTaken ())) z) :
    ((Release.Boundary.entryEsr z).toNat >>> 26) % 64 = 0x24 ∧
      (Release.Boundary.entryEsr z).getLsbD 6 = true := by
  obtain ⟨t,tr,tm,_,_,prop⟩ := st1b_late_decode_events (real := real) H reach init
  obtain ⟨_,g,p,zFrame⟩ := sve_stage_one_entry H reach (by rw [pc]; rfl) view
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
    rw [zFrame,init]
    exact src
  obtain ⟨u,d,ur,um,_,hq,go⟩ := St1bRegistry.finish_to_store t hp hx hz
  have hr := ur.trans tr
  have hm := um.trans tm
  have cfg := sve_late_cfg H reach init hr
  have im := (hm.trans same).trans image
  have wb := SveLate.wb (word := 0xe400e000#32) cfg im
  have mem : MemPremises s := by cases H.tr <;> assumption
  obtain ⟨phase,ram,access,inv⟩ := sve_fetch_frame H reach mem
  have live := Decode.cycleExecReady_sameRegs (t := u) hr (cycleExecReady_see sX st1bBi.seeIndex phase)
  obtain ⟨back,mp,iv⟩ := sve_walk_frame ram access inv hr hm live
  have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
  obtain ⟨y,bad,ec,bit,_⟩ := sve_late_write_esr cfg wb im
    (by rw [hr]; exact ready.aarch64)
    back mp iv hq (address 0 16 4094#64) (by decide) (by decide) live
    (by rw [hr]; exact inv.1.1.2.1.2) (by rw [hr]; exact sve_fetch_match H reach matched)
  have sameExit := prop y (go.trans bad)
  rw [dec] at sameExit
  cases sameExit
  exact ⟨ec,bit⟩

end IsaWitness.Chip.GB10
