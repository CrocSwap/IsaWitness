/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.St1bBrReady
public import IsaWitness.Chip.GB10.St1bBrTransferCut
public import IsaWitness.Chip.GB10.St1bBrStageOnePc
public import IsaWitness.Chip.GB10.SveRetiredPc
public import IsaWitness.Chip.GB10.SveReachedPc
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
public import IsaWitness.Chip.GB10.SveOtherByte
public import IsaWitness.Chip.GB10.SveSiteFinish
public import IsaWitness.Chip.GB10.SveSiteGates
public import IsaWitness.Chip.GB10.SveRetiredUser
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Chip.GB10.St1bBiStageOneFinal
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
public import IsaWitness.Chip.GB10.SveStageOneFinish
public import IsaWitness.Chip.GB10.SveStageOneByte
public import IsaWitness.Chip.GB10.SveWalkFrame
public import IsaWitness.Chip.GB10.SveCrossFaultSat
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Chip.GB10.SveStoreFaultSat
import all IsaWitness.Std.Forms.Sve.Bytes.StoreCompleted
import IsaWitness.Std.Forms.Sve.St1bBr.Binding
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Fields
import IsaWitness.Std.Forms.Sve.St1bBr.Decode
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

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Chip
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
set_option autoImplicit false

open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBr IsaWitness.Std.Forms.Sve.Bytes
set_option exponentiation.threshold 2048
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

private theorem sameP (r t : Regs) (i : Fin 16) (h : r._P = t._P) :
    pValue i 16 r = pValue i 16 t := by
  unfold pValue
  rw [h]

private theorem sameZ (r t : Regs) (i : Fin 32) (h : r._Z = t._Z) :
    zValue i 128 r = zValue i 128 t := by
  unfold zValue
  rw [h]

private theorem brStore {v t : State} {d : AccessDescriptor}
    (ok : Mem_set 0#64 1 d 123#8 v = .ok () t) :
    (Bytes.store 1#16 123#128 8 16 (address (0,0)) d).run v = .ok () t := by
  have eq : address (0,0) = St1bBi.address 0 16 0 := by rfl
  rw [eq]
  exact store_one_byte ok

public theorem st1bBr_site_retired :
    let w := 0xe4004000#32
    ∃ (s sF sX t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (drawn : __InstrEnc × BitVec 32) (q : Query),
      q.word = w ∧ (decoder Empty).select q = some st1bBrKey ∧
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w ∧
      s.regs._PC = 0x0100000000000000#64 ∧
      s.regs = { (Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs) with _PC := 0x0100000000000000#64 } ∧
      ∀ (real : Type) [SailReal real],
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        ∃ u final, PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final ∧
          (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
          final.regs.PSTATE.EL = EL0 ∧ final.regs._PC = s.regs._PC + 4#64 := by
  intro w
  let q := St1bBrRegistry.query
  have eq : q.word = w := rfl
  have sel : (decoder Empty).select q = some st1bBrKey :=
    pattern_first masks_separated St1bBrRegistry.row_mem St1bBrRegistry.row_active
  obtain ⟨s,sF,sX,c,acc,drawn,H,mem,matched,view,reach,init,hg,hp,hz,mapping⟩ :=
    sve_other_byte 0xe4004000#32 (by decide +kernel)
  let x : Fields := ⟨0,0,0,0,0⟩
  have enc : encode x = 0xe4004000#32 := by change encode ⟨0,0,0,0,0⟩ = _; decide +kernel
  obtain ⟨phase,ram,prem,inv⟩ := sve_fetch_frame H reach mem
  obtain ⟨u,ur,um,route⟩ := sve_site_finish H reach init st1bBr.seeIndex (finish x)
  have mask : pValue (pg x) 16 u.regs = 1#16 := by
    have frame : u.regs._P = s.regs._P := by rw [ur]; exact hp
    rw [sameP _ _ _ frame, init]
    rfl
  have base0 : Bytes.base x.rn u.regs = 0#64 := by
    rw [ur]
    change (sX.regs.gpr[x.rn.toNat]?).getD 0 = 0#64
    rw [hg,init]
    rfl
  have off : offset x.rm u.regs = 0#64 := by
    rw [ur]
    change (sX.regs.gpr[x.rm.toNat]?).getD 0 = 0#64
    rw [hg,init]
    rfl
  obtain ⟨v,seed,vr,vm,_,go⟩ :=
    St1bBrRegistry.active_transfer_cut x 128 u 1#16 mask (by decide +kernel) (.inl (by decide +kernel))
  have regs := vr.trans ur
  have same := vm.trans um
  have live := Decode.cycleExecReady_sameRegs (t := v) regs (cycleExecReady_see sX st1bBr.seeIndex phase)
  obtain ⟨back,mp,iv⟩ := sve_walk_frame ram prem inv regs same live
  obtain ⟨cfg,rd,wr⟩ := mapping v _ regs same
  have qv := sveByteWriteQ_accSVEV2 v false true true seed
  obtain ⟨t,ok,put⟩ := first_store back mp iv qv cfg wr 123#8
  have source : zValue (zt x) 128 u.regs = 123#128 := by
    have frame : u.regs._Z = s.regs._Z := by rw [ur]; exact hz
    rw [sameZ _ _ _ frame, init]
    exact source_zero
  have result : (finish x 128).run u = .ok () t := by
    refine go.trans ?_
    rw [base0,off,source,← vr]
    rw [show width x = 8 by decide +kernel,show lanes x 128 = 16 by decide +kernel]
    exact brStore ok
  refine ⟨s,sF,sX,t,c,acc,drawn,q,eq,sel,H,mem,matched,view,reach,by rw [init],init,?_⟩
  intro real _
  have dec : (__DecodeA64 (real := real) sX.regs._PC.toNat w : SailM Unit) sX = .ok () t := by
    have ready := sve_fetch_ready st1bBr (by decide +kernel) rfl H reach
    let entry : State := {sX with regs := Register.SEE.set st1bBr.seeIndex sX.regs}
    have on := (sve_site_gates H reach init).2.2.2.2.2.2.2.2.2.2.1
    unfold w
    rw [← enc,(binding x).dispatch real _ sX (decide_eq_true ready.seeLt)]
    exact (decode_eq x entry true ⟨ready.el0,ready.aarch64,ready.noAArch32Above,ready.aa64el0,
      ready.securityEncoding,ready.implementationParameters⟩ on).trans (route.trans result)
  have ok := sve_decode_ok phase dec
  obtain ⟨u,final,top,retired,done⟩ := gb10_sve_top_retired H reach mem q eq matched ok
  have out := (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1
  refine ⟨ok,u,final,retired,done,top,sve_retired_user out ok retired done,?_⟩
  have liveT := out.2.2
  rw [ok,cycleOutcomeReady_ok_iff] at liveT
  obtain ⟨pc,branch,latch⟩ := gb10_st1bBr_stage_one_pc (real := real) q sX sel
    (sve_fetch_ready st1bBr (by decide +kernel) rfl H reach) phase inv.1.1.2.1.2
    (sve_fetch_match H reach matched) ram prem inv t ok
  obtain ⟨fetch,clear⟩ := sve_reached_pc H reach
  rw [sve_retired_pc liveT latch (branch.trans clear) retired done,pc,fetch]

end IsaWitness.Chip.GB10
