/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveMappedNext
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

public theorem st1bBi_idle_next :
    let w := 0xe401e401#32
    ∃ (s sF sX t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (drawn : __InstrEnc × BitVec 32) (q : Query),
      q.word = w ∧ (decoder Empty).select q = some st1bBiKey ∧
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      s.regs = Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs ∧
      s.regs._PC = 0#64 ∧ fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w ∧
      t.mem = sX.mem ∧ ∀ (real : Type) [SailReal real],
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        ∃ u final, PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final ∧
          final.regs._PC = 4#64 ∧ (__TopLevel (real := real) () : SailM Unit) s = .ok () final := by
  intro w
  obtain ⟨q,eq,_,sel,_⟩ := SveLibc.selected_at (pc := 0xa1bac) (w := 0xe401e401#32)
    (k := st1bBiKey) (by simp)
  obtain ⟨s,sF,sX,c,acc,drawn,H,mem,matched,view,reach,init⟩ :=
    sve_word_initial 0xe401e401#32 (by decide +kernel)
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
  refine ⟨s,sF,sX,t,c,acc,drawn,q,eq,sel,H,mem,matched,init,by rw [init]; rfl,view,reach,tm.trans um,?_⟩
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
  have next : final.regs._PC = 4#64 := by
    rw [sve_mapped_next H reach matched mem q eq sel (.inr (.inr (.inr rfl))) ok retired done,init]
    rfl
  exact ⟨ok,u,final,retired,done,next,top⟩

end IsaWitness.Chip.GB10
