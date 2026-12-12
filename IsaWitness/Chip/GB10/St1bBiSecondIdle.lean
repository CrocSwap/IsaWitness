/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveWordMapped
public import IsaWitness.Chip.GB10.St1bBiStageOneIdle
public import IsaWitness.Chip.GB10.SveRetiredRegs
public import IsaWitness.Chip.GB10.SveRetiredMemory
public import IsaWitness.Chip.GB10.SveRetiredPc
public import IsaWitness.Chip.GB10.SveReachedPc
public import IsaWitness.Chip.GB10.SveRetiredUser
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
public import IsaWitness.Chip.GB10.SveStageOneFinish
import all IsaWitness.Chip.GB10.SveFetchRegisters
public import IsaWitness.Chip.GB10.St1bBiEmptyOutcome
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

/-- The mapped second ST1B uses an empty P1 and fetches without a descriptor update.
It retires at PC 4 with the original memory and all three data register banks. -/
public theorem st1bBi_second_idle :
    let w := 0xe401e401#32
    ∃ (s sF sX t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (drawn : __InstrEnc × BitVec 32) (q : Query),
      q.word = w ∧ (decoder Empty).select q = some st1bBiKey ∧
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w ∧
      s.regs._PC = 0#64 ∧ s.regs._P[1].setWidth 16 = 0#16 ∧ sX.mem = s.mem ∧ t.mem = sX.mem ∧ ∀ (real : Type) [SailReal real],
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        ∃ u final, PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final ∧
          (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
          final.regs.PSTATE.EL = EL0 ∧ final.regs._PC = 4#64 ∧ final.mem = s.mem ∧
          final.regs.gpr = s.regs.gpr ∧ final.regs._P = s.regs._P ∧ final.regs._Z = s.regs._Z := by
  intro w
  obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at (pc := 0xa1bac) (w := 0xe401e401#32)
    (k := st1bBiKey) (by simp)
  obtain ⟨s,sF,sX,c,acc,drawn,H,mem,matched,view,reach,pc0,mx,init⟩ :=
    sve_word_mapped 0xe401e401#32 (by decide +kernel)
  let x : Fields := ⟨0,1,1,0,1⟩
  have enc : encode x = 0xe401e401#32 := by change encode ⟨0,1,1,0,1⟩ = _; decide +kernel
  obtain ⟨phase,ram,prem,inv⟩ := sve_fetch_frame H reach mem
  obtain ⟨u,ur,um,route⟩ := sve_stage_one_finish H reach init st1bBi.seeIndex (finish x)
  have hp := SveFetchExample.predicate_frame H reach
  have mask : pValue (pg x) 16 u.regs = 0#16 := by
    unfold pValue
    rw [ur]
    change Sail.BitVec.castWidth (Sail.BitVec.extractLsb sX.regs._P[pg x] (Sail.Int.toNatChecked (16 -i 1)) 0) = 0#16
    rw [hp,init]
    rfl
  have live := Decode.cycleExecReady_sameRegs (t := u) ur (cycleExecReady_see sX st1bBi.seeIndex phase)
  obtain ⟨t,result,tm,_,_⟩ := St1bBiRegistry.empty_finish_safe x 128 u live
    (.inl (by decide +kernel)) mask
  refine ⟨s,sF,sX,t,c,acc,drawn,q,eq,sel,H,mem,matched,view,reach,pc0,by rw [init]; rfl,mx,tm.trans um,?_⟩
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
  have out := (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1
  have ready := out.2.2
  rw [ok,cycleOutcomeReady_ok_iff] at ready
  have selReady := sve_fetch_ready st1bBi (by decide +kernel) rfl H reach
  have qok : (__DecodeExecute (real := real) .__A64 q.word : SailM Unit) sX = .ok () t := by rw [eq]; exact ok
  have regs := gb10_st1bBi_stage_one_frame q sX sel selReady phase inv.1.1.2.1.2
    (sve_fetch_match H reach matched) ram prem inv t qok
  obtain ⟨pc,br⟩ := sve_reached_pc H reach
  have encT : ThisInstrA64 t.regs := by
    rw [regs,thisInstrA64_iff]
    exact thisInstrA64_iff.mp inv.1.1.2.1.2
  have bt : t.regs.__BranchTaken = false := by rw [regs]; exact br
  obtain ⟨_,g,p,v⟩ := sve_stage_one_entry H reach (by rw [pc0]; rfl) view
  obtain ⟨gf,pf,vf⟩ := sve_retired_regs ready retired done
  refine ⟨ok,u,final,retired,done,top,sve_retired_user out ok retired done,?_,
    (sve_retired_memory ready retired done).1.trans (tm.trans (um.trans mx)),?_,?_,?_⟩
  · rw [sve_retired_pc ready encT bt retired done,regs]
    change sX.regs._PC + 4#64 = _
    rw [pc,pc0]; rfl
  · rw [gf,regs]; exact g
  · rw [pf,regs]; exact p
  · rw [vf,regs]; exact v

end IsaWitness.Chip.GB10
