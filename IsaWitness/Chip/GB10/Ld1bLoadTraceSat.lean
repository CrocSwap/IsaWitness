/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bLoadReads
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Bytes.TransferFault
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Base.Run.Defs
public import IsaWitness.Chip.GB10.SveMappedNext
public import IsaWitness.Chip.GB10.Ld1bFirstLow
public import IsaWitness.Chip.GB10.SveRetiredRegs
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
public import IsaWitness.Chip.GB10.SveStageOneFinish
public import IsaWitness.Chip.GB10.SveStageOneByte
public import IsaWitness.Chip.GB10.SveWalkFrame
public import IsaWitness.Chip.GB10.SveCrossFaultSat
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
public import IsaWitness.Chip.GB10.Ld1bBiSeedCut
public import IsaWitness.Chip.GB10.Ld1bOneLane
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Binding
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Fields
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Decode
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.VectorCycleReady
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Chip.GB10.Ld1bRegistryInv
import all IsaWitness.Chip.GB10.Ld1bRegistryReady
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Chip.GB10.SveDecodeOk
public import IsaWitness.Chip.GB10.SveTopOutcome
public import IsaWitness.Chip.GB10.SveWordWitness
public import IsaWitness.Chip.GB10.SveLibcSelect

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.Ld1bBi IsaWitness.Std.Forms.Sve.Bytes
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

public theorem ld1b_load_trace_sat :
    let w := 0xa400a020#32
    ∃ (s sF sX t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (drawn : __InstrEnc × BitVec 32) (q : Query) (value : BitVec 8),
      q.word = w ∧ (decoder Empty).select q = some ld1bBiKey ∧
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      s.regs = Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs ∧
      s.regs._PC = 0#64 ∧ fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w ∧
      sX.mem.get? 0x20000 = some value ∧
      ∃ (v r : State) (seed : AccessDescriptor) (data : BitVec 8) (initial : BitVec 128),
        let d := Mem.accSVEV2 .MemOp_LOAD false true true seed v.regs
        v.regs = Register.SEE.set ld1bBi.seeIndex sX.regs ∧ v.mem = sX.mem ∧
        Mem_read 0#64 1 d v = .ok value r ∧
        (load 1#16 0 16 (address 0 16 0) d data initial).run v = .ok () t ∧
        t.events = r.events ∧
        (∃ (a : State) (result : BitVec 128),
          Completed (fun i => Mem_read (address 0 16 0 i) 1 d) [0] v a ∧ t.events = a.events ∧
          ((List.range' 0 16).foldlM (m := SailM) (fun b (i : Nat) =>
            if Mask.active 1#16 8 i then do
              let byte ← Mem_read (address 0 16 0 i) 1 d
              pure (Fill.put i byte b)
            else pure (Fill.put i 0#8 b)) initial) v = .ok result a ∧
          (Write.writeZ 0 result).run a = .ok () t) ∧
        ∀ (real : Type) [SailReal real],
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        ∃ u final, PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final ∧
          final.regs._PC = 4#64 ∧ (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
          SimdReg.readV 0 8 final.regs = value := by
  intro w
  obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at (pc := 0xa1ba0) (w := 0xa400a020#32)
    (k := ld1bBiKey) (by simp)
  obtain ⟨s,sF,sX,c,acc,drawn,H,mem,matched,view,reach,init,hg,hp,hz,mapping⟩ :=
    sve_stage_one_byte 0xa400a020#32 (by decide +kernel)
  let x : Fields := ⟨0,0,1,0⟩
  have enc : encode x = 0xa400a020#32 := by change encode ⟨0,0,1,0⟩ = _; decide +kernel
  obtain ⟨phase,ram,prem,inv⟩ := sve_fetch_frame H reach mem
  obtain ⟨u,ur,um,route⟩ := sve_stage_one_finish H reach init ld1bBi.seeIndex (finish x)
  have mask : pValue (pg x) 16 u.regs = 1#16 := by
    unfold pValue
    rw [ur]
    change Sail.BitVec.castWidth (Sail.BitVec.extractLsb sX.regs._P[pg x] (Sail.Int.toNatChecked (16 -i 1)) 0) = 1#16
    rw [hp,init]
    rfl
  have base0 : Bytes.base x.rn u.regs = 0#64 := by
    rw [ur]
    change (sX.regs.gpr[x.rn.toNat]?).getD 0 = 0#64
    rw [hg,init]
    rfl
  obtain ⟨v,initial,data,seed,vr,vm,_,go⟩ :=
    Ld1bRegistry.seed_cut x 128 u 1#16 mask (by decide +kernel) (.inl (by decide +kernel))
  have regs := vr.trans ur
  have same := vm.trans um
  have live := Decode.cycleExecReady_sameRegs (t := v) regs (cycleExecReady_see sX ld1bBi.seeIndex phase)
  obtain ⟨back,mp,iv⟩ := sve_walk_frame ram prem inv regs same live
  obtain ⟨cfg,rd,wr⟩ := mapping v _ regs same
  have qv := sveByteReadQ_accSVEV2 v false true true seed
  obtain ⟨value,r,ok,_,_,read⟩ := sve_first_byte back mp iv qv cfg rd
  obtain ⟨t,loaded,ev,write,_⟩ := Ld1bRegistry.one_lane ok data initial
  have result : (finish x 128).run u = .ok () t := by
    refine go.trans ?_
    rw [base0,← vr]
    exact loaded
  refine ⟨s,sF,sX,t,c,acc,drawn,q,value,eq,sel,H,mem,matched,init,by rw [init]; rfl,view,reach,by rwa [same] at read,
    v,r,seed,data,initial,regs,same,ok,loaded,ev,?_,?_⟩
  · obtain ⟨a,result,reads,events,fold,wrote,_⟩ := ld1b_load_reads _ _ _ _ _ _ _ _ _ loaded
    rw [show ((List.range' 0 16).filter fun (i : Nat) => Mask.active 1#16 8 i) = [0] by decide +kernel] at reads
    exact ⟨a,result,reads,events,fold,wrote⟩
  intro real _
  have dec : (__DecodeA64 (real := real) sX.regs._PC.toNat w : SailM Unit) sX = .ok () t := by
    have ready := sve_fetch_ready ld1bBi (by decide +kernel) rfl H reach
    let entry : State := {sX with regs := Register.SEE.set ld1bBi.seeIndex sX.regs}
    have on := (sve_stage_one_gates H reach init).2.2.2.2.2.2.2.2.2.2.1
    unfold w
    rw [← enc,(binding x).dispatch real _ sX (decide_eq_true ready.seeLt)]
    exact (decode_eq x entry true ⟨ready.el0,ready.aarch64,ready.noAArch32Above,ready.aa64el0,
      ready.securityEncoding,ready.implementationParameters⟩ on).trans (route.trans result)
  have ok := sve_decode_ok phase dec
  obtain ⟨u,final,top,retired,done⟩ := gb10_sve_top_retired H reach mem q eq matched ok
  have next : final.regs._PC = 4#64 := by
    rw [sve_mapped_next H reach matched mem q eq sel (.inr (.inr (.inl rfl))) ok retired done,init]
    rfl
  have liveT := (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1.2.2
  rw [ok,cycleOutcomeReady_ok_iff] at liveT
  have vec := (sve_retired_regs liveT retired done).2.2
  refine ⟨ok,u,final,retired,done,next,top,?_⟩
  unfold SimdReg.readV
  rw [vec]
  exact ld1b_first_low initial value r t write

end IsaWitness.Chip.GB10
