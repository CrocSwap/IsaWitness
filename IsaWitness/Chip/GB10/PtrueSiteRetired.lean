/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveV2DecodeOutcome
import IsaWitness.Chip.GB10.PtrueSiteFinish
public import IsaWitness.Chip.GB10.SveOtherReady
public import IsaWitness.Chip.GB10.PtrueRegistered
import all IsaWitness.Chip.GB10.PtrueRegistryGate
import all IsaWitness.Chip.GB10.SveFetchRegisters
import all IsaWitness.Std.Forms.Sve.Ptrue.Binding
import all IsaWitness.Std.Forms.Sve.Ptrue.Body
import all IsaWitness.Std.Forms.Sve.Ptrue.Fields
import all IsaWitness.Std.Forms.Sve.Ptrue.Decode
import IsaWitness.Chip.GB10.SveRetiredUser
public import IsaWitness.Chip.GB10.SveRetiredRegs
public import IsaWitness.Chip.GB10.SveSiteFinish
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
open IsaWitness.Std.Forms.Sve.Ptrue
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
private theorem initial_predicate :
    (Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs)._P[0]'(by decide) = 1#256 := by
  decide +kernel

private theorem site_decode {s sF sX : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32}
    (H : SveFetchHyp s c acc) (reach : ReachExec s sF sX drawn 0x25d8e3e0#32)
    (init : s.regs = { (Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs) with _PC := 0x0100000000000000#64 }) :
    ∃ t : State, t.regs._P[0]'(by decide) = 0x101#256 ∧ ∀ (real : Type) [SailReal real],
      (__DecodeA64 (real := real) sX.regs._PC.toNat 0x25d8e3e0#32 : SailM Unit) sX = .ok () t := by
  let x : Fields := ⟨3,31,0⟩
  have enc : encode x = 0x25d8e3e0#32 := by change encode ⟨3,31,0⟩ = _; decide +kernel
  obtain ⟨a,ar,_,route⟩ := sve_site_finish H reach init ptrue.seeIndex (fun vl => finish 0 vl 64 31)
  have old : a.regs._P[0]'(by decide) = 1#256 := by
    rw [ar]
    change sX.regs._P[0]'(by decide) = _
    rw [SveFetchExample.predicate_frame H reach,init]
    exact initial_predicate
  obtain ⟨t,result,pt⟩ := ptrue_site_finish a old
  refine ⟨t,pt,?_⟩
  intro real _
  have ready := sve_fetch_ready ptrue (by decide +kernel) rfl H reach
  let entry : State := {sX with regs := Register.SEE.set ptrue.seeIndex sX.regs}
  have on := (sve_site_gates H reach init).2.2.2.2.2.2.2.2.2.2.1
  rw [← enc,(binding x).dispatch real _ sX (decide_eq_true ready.seeLt)]
  refine (decode_eq x entry true (v2_see_config ready _) on).trans ?_
  unfold body
  have wd : width x = 64 := by change width ⟨3,31,0⟩ = 64; decide +kernel
  rw [wd]
  exact route.trans result

public theorem ptrue_site_retired :
    let w := 0x25d8e3e0#32
    ∃ (s sF sX t : State) (c : Translate.Cfg) (acc : AccessDescriptor)
      (drawn : __InstrEnc × BitVec 32) (q : Query),
      q.word = w ∧ (decoder Empty).select q = some ptrueKey ∧
      SveFetchHyp s c acc ∧ Mem.Store.MemPremises s ∧ MatchesChipFull gb10 s.regs ∧
      fetchWord? s s.regs._PC = some w ∧ ReachExec s sF sX drawn w ∧
      s.regs._PC = 0x0100000000000000#64 ∧ sX.mem = s.mem ∧
      s.regs = { (Ld1bRegistry.regsAt 1 0 (-1) (some 123) CntbRegistry.start.regs) with _PC := 0x0100000000000000#64 } ∧
      t.regs._P[0]'(by decide) = 0x101#256 ∧ ∀ (real : Type) [SailReal real],
        (__DecodeExecute (real := real) .__A64 w : SailM Unit) sX = .ok () t ∧
        ∃ u final, PMUEvent PMU_EVENT_INST_RETIRED t = .ok () u ∧ userEnd u = .ok () final ∧
          (__TopLevel (real := real) () : SailM Unit) s = .ok () final ∧
          final.regs.PSTATE.EL = EL0 ∧ final.regs._P[0]'(by decide) = 0x101#256 := by
  intro w
  let q := PtrueRegistry.query
  have eq : q.word = w := rfl
  obtain ⟨s,sF,sX,c,acc,drawn,H,mem,matched,view,reach,pc,same,init⟩ :=
    sve_other_ready 0x25d8e3e0#32 (by decide +kernel)
  obtain ⟨t,pt,dec⟩ := site_decode H reach init
  have sel : (decoder Empty).select q = some ptrueKey := PtrueRegistry.registered.1
  refine ⟨s,sF,sX,t,c,acc,drawn,q,eq,sel,H,mem,matched,view,reach,pc,same,init,pt,?_⟩
  intro real _
  have ok := sve_decode_ok (sve_fetch_frame H reach mem).1 (dec real)
  obtain ⟨u,final,top,retired,done⟩ := gb10_sve_top_retired H reach mem q eq matched ok
  have user := sve_retired_user (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1 ok retired done
  have liveT := (gb10_sve_fetch_release (real := real) H reach mem q eq matched).2.1.2.2
  rw [ok,cycleOutcomeReady_ok_iff] at liveT
  have vec := (sve_retired_regs liveT retired done).2.1
  refine ⟨ok,u,final,retired,done,top,user,?_⟩
  rw [vec]
  exact pt

end IsaWitness.Chip.GB10
