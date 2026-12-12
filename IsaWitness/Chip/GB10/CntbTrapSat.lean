/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbTrapRoute
import all IsaWitness.Chip.GB10.CntbTrapRoute
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Cycle.Proof.S3El3TrapsGap
import all IsaWitness.Std.Cycle.Proof.S3SeeClean
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall.Core
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.UserView.Cycle.Internal.ThisInstrA64
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Forms.Sve.Cntb IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace IsaWitness.Chip.GB10.CntbRegistry
open S3StoreOkSat
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

private theorem base_ready : Ready cntb s1 := by
  have h := (gb10_discharges_L1 (vheWitnessMatches (-1)) (vheWitnessMairReady (-1))).userReady
    .«CNTD_R_S__» rfl rfl (by decide) (by intro _ h; cases h)
  exact ⟨rfl, rfl, h.aa64el0, by decide +kernel, (by intro k hk; cases hk),
    h.noAArch32Above, h.implementationParameters, h.securityEncoding, h.census⟩

private theorem trap {u : State} (hi : ExecInvW [.bInt .SEE] s1 u)
    (avail : haveEL u.regs EL3 = true) :
    ∃ t, (enterTrap .Exception_SVEAccessTrap 0#25 EL3).run u =
      .error (.User (.Error_ExceptionTaken ())) t ∧ t.regs.PSTATE.EL = 3#2 := by
  obtain ⟨record,before,hk,hp,same,eq⟩ := enterTrap_handoff .Exception_SVEAccessTrap 0#25 EL3 u
  obtain ⟨t,ran,_,receipt,_⟩ := takeException_taken_any EL3 (.inr (.inr rfl)) record u.regs._PC 0 u before
    hi.1.1.1 hi.1.1.2.1.1 (encNeT16_of_execInvW hi) same avail
    (fun h => absurd h (by decide)) (.inr (.inl hk)) hp
  refine ⟨t,eq.trans ran,?_⟩
  obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := receipt
  simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  <;> rfl

public theorem trapped :
    ∃ s t : State, (∀ p ∈ patterns, p.active query.word query.floor → Ready p.descriptor s) ∧
      ExecInv s s ∧ DataMemoryBacked s ∧ Mem.Store.MemPremises s ∧ t.regs.PSTATE.EL = 3#2 ∧
      ∀ (real : Type) [SailReal real] (pc : Int), (__DecodeA64 (real := real) pc query.word : SailM Unit) s =
        .error (.User (.Error_ExceptionTaken ())) t := by
  let s := {s1 with regs := Register.SEE.set 1346 s1.regs}
  let u := BtiStep.bumpsState (el2Sites s.regs) (BtiStep.bumpsState (hostSites s.regs) (bumpState 1710 s))
  have hi : ExecInvW [.bInt .SEE] s1 s1 := ⟨s1_inv.1,Exception.restore_self _ _⟩
  have h1 := bumpsState_same (hostSites s.regs) (bumpState 1710 s)
  have h2 := bumpsState_same (el2Sites s.regs) (BtiStep.bumpsState (hostSites s.regs) (bumpState 1710 s))
  have hu : ExecInvW [.bInt .SEE] s1 u :=
    execInvW_of_same (execInvW_set_see _ (BtiStep.see_frames 1346) hi)
      (h2.1.trans h1.1) (h2.2.1.trans h1.2.1) (h2.2.2.1.trans h1.2.2.1)
  obtain ⟨t,ran,el⟩ := trap hu (by decide +kernel)
  refine ⟨s1,t,?_,s1_inv.1,MappedRW.dataBacked,MappedRW.memPremises,el,?_⟩
  · intro p hp ha
    have hk := active_unique masks_separated hp row_mem ha row_active
    simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact base_ready | exfalso; revert hk; decide +kernel
  · intro real _ pc
    let x : Fields := ⟨0#4,31#5,0#5⟩
    have cfg : ReadyBtiStep.ExecutionConfig s.regs :=
      ⟨rfl,rfl,base_ready.aa64el0,base_ready.noAArch32Above,base_ready.implementationParameters⟩
    have enc : encode x = query.word := cntbPilot.1
    rw [← enc,(binding x).dispatch real pc s1 (decide_eq_true base_ready.seeLt)]
    exact (decode_eq x s true cfg rfl).trans (body_trap.trans ran)

end IsaWitness.Chip.GB10.CntbRegistry
