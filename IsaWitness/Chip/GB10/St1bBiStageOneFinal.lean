/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveStageOneFinish
public import IsaWitness.Chip.GB10.SveStageOneByte
public import IsaWitness.Chip.GB10.SveWalkFrame
public import IsaWitness.Chip.GB10.SveCrossFaultSat
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteQLift
public import IsaWitness.Chip.GB10.St1bBiTransferCut
import all IsaWitness.Chip.GB10.SveStoreMapping
import all IsaWitness.Chip.GB10.SveStoreFaultSat
import all IsaWitness.Std.Forms.Sve.Bytes.StoreCompleted
import all IsaWitness.Std.Forms.Sve.St1bBi.Binding
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Fields
import all IsaWitness.Std.Forms.Sve.St1bBi.Decode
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

open IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.Forms.Sve.Bytes
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem byte_fields :
    let x : Fields := ⟨0,0,0,0,0⟩
    width x = 8 ∧ lanes x 128 = 16 := by decide +kernel
private theorem store_one_byte {v t : State} {a : AccessDescriptor}
    (ok : Mem_set 0#64 1 a 123#8 v = .ok () t) :
    (Bytes.store 1#16 123#128 8 16 (address 0 16 0#64) a).run v = .ok () t := by
  apply (store_completed ..).mpr
  rw [show ((List.range' 0 16).filter fun (i : Nat) => Mask.active 1#16 (8 : Nat) i) = [0] by decide +kernel]
  exact .cons ok (.nil _)

set_option exponentiation.threshold 2048 in
private theorem source_zero :
    zValue 0 128 (Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs) = 123#128 := by
  rfl

private theorem store_bridge {v t : State} {seed : AccessDescriptor}
    (ok : Mem_set 0#64 1 (Mem.accSVEV2 .MemOp_STORE false true true seed v.regs)
      123#8 v = .ok () t) :
    let x : Fields := ⟨0,0,0,0,0⟩
    (Bytes.store 1#16 123#128 (width x) (lanes x 128)
      (address x.imm4.toInt (lanes x 128) 0#64)
      (Mem.accSVEV2 .MemOp_STORE false true (x.rn.toNat != 31) seed v.regs)).run v = .ok () t := by
  intro x
  rw [byte_fields.1,byte_fields.2]
  exact store_one_byte ok

public theorem st1bBi_stage_one_retired :
    let w := 0xe400e000#32
    ∃ (s sF sX t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (drawn : __InstrEnc × BitVec 32) (q : Query),
      q.word = w ∧ (decoder Empty).select q = some st1bBiKey ∧
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w ∧
      t.mem = sX.mem.insert 0x20000 123#8 ∧ ∀ (real : Type) [SailReal real],
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        ∃ u final, PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final ∧
          (__TopLevel (real := real) () : SailM Unit) s = .ok () final := by
  intro w
  obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at (pc := 0xa1ba8) (w := 0xe400e000#32)
    (k := st1bBiKey) (by simp)
  obtain ⟨s,sF,sX,c,acc,drawn,H,mem,matched,view,reach,init,hg,hp,hz,mapping⟩ :=
    sve_stage_one_byte 0xe400e000#32 (by decide +kernel)
  let x : Fields := ⟨0,0,0,0,0⟩
  have enc : encode x = 0xe400e000#32 := by change encode ⟨0,0,0,0,0⟩ = _; decide +kernel
  obtain ⟨phase,ram,prem,inv⟩ := sve_fetch_frame H reach mem
  obtain ⟨u,ur,um,route⟩ := sve_stage_one_finish H reach init st1bBi.seeIndex (finish x)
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
  obtain ⟨v,seed,vr,vm,_,go⟩ :=
    St1bBiRegistry.active_transfer_cut x 128 u 1#16 mask (by decide +kernel) (.inl (by decide +kernel))
  have regs := vr.trans ur
  have same := vm.trans um
  have live := Decode.cycleExecReady_sameRegs (t := v) regs (cycleExecReady_see sX st1bBi.seeIndex phase)
  obtain ⟨back,mp,iv⟩ := sve_walk_frame ram prem inv regs same live
  obtain ⟨cfg,rd,wr⟩ := mapping v _ regs same
  have qv := sveByteWriteQ_accSVEV2 v false true true seed
  obtain ⟨t,ok,put⟩ := first_store back mp iv qv cfg wr 123#8
  have source : zValue (zt x) 128 u.regs = 123#128 := by
    unfold zValue
    rw [ur]
    change Sail.BitVec.castWidth (Sail.BitVec.extractLsb sX.regs._Z[zt x] (Sail.Int.toNatChecked (128 -i 1)) 0) = 123#128
    rw [hz,init]
    exact source_zero
  have result : (finish x 128).run u = .ok () t := by
    refine go.trans ?_
    rw [base0,source,← vr]
    exact store_bridge ok
  refine ⟨s,sF,sX,t,c,acc,drawn,q,eq,sel,H,mem,matched,view,reach,by rw [put,same],?_⟩
  intro real _
  have dec : (__DecodeA64 (real := real) sX.regs._PC.toNat w : SailM Unit) sX = .ok () t := by
    have ready := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
    let entry : State := {sX with regs := Register.SEE.set st1bBi.seeIndex sX.regs}
    have on := (sve_stage_one_gates H reach init).2.2.2.2.2.2.2.2.2.2.1
    unfold w
    rw [← enc,(binding x).dispatch real _ sX (decide_eq_true ready.seeLt)]
    exact (decode_eq x entry true ⟨ready.el0,ready.aarch64,ready.noAArch32Above,ready.aa64el0,
      ready.securityEncoding,ready.implementationParameters⟩ on).trans (route.trans result)
  have ok := sve_decode_ok phase dec
  obtain ⟨u,final,top,retired,done⟩ := gb10_sve_top_retired H reach mem q eq matched ok
  exact ⟨ok,u,final,retired,done,top⟩

end IsaWitness.Chip.GB10
