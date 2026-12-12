/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.St1bRegistryGate
public import IsaWitness.Chip.GB10.Ld1bRegistryGate
import all IsaWitness.Std.Forms.Sve.St1bBi.Decode
import all IsaWitness.Std.Forms.Sve.St1bBi.Binding
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Chip.GB10.CntbRegistryReady
public import IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
public import IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.ReadyBtiStep

import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Forms.Sve.St1bBi.Fields
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBi IsaWitness.Std.SimdLength
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.Regime
namespace IsaWitness.Chip.GB10.St1bRegistry.Negative
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
private def fields : Forms.Sve.St1bBi.Fields := ⟨0,15,0,0,0⟩

/-- ST1B Z0.B, P0, [X0, #-1, MUL VL]. -/
private theorem encoding : Forms.Sve.St1bBi.encode fields = 0xe40fe000#32 := by decide +kernel

private def row : Pattern model := ⟨st1bBiKey,st1bBi⟩

private theorem row_mem : row ∈ patterns := by simp [patterns,row]

private theorem row_active : row.active 0xe40fe000#32 (-1) := ⟨of_decide_eq_true rfl,by
  change 0xe40fe000#32 &&& st1bBi.mask = st1bBi.value
  decide +kernel⟩

private def query : Query := ⟨0xe40fe000#32,-1,row,row_mem,row_active⟩

private noncomputable def start : State :=
  let s := Ld1bRegistry.start 1#16 16#64
  {s with regs := SimdReg.updateZ 0 0xab#2048 s.regs}

private theorem ready : Ready st1bBi start := by
  have h := CntbRegistry.ready
  refine ⟨h.el0,h.aarch64,h.aa64el0,?_,(by intro k hk; cases hk),h.noAArch32Above,?_,?_,?_⟩
  · exact Int.lt_trans h.seeLt (by decide +kernel : cntb.seeIndex < st1bBi.seeIndex)
  · have impl := h.implementationParameters
    unfold ImplementationParametersWellFormed at impl ⊢
    exact impl
  · unfold SecurityEncodingValid
    exact h.securityEncoding
  · obtain ⟨a,b,c,d,e,f,g⟩ := h.census
    exact ⟨a,b,c,d,e,f,⟨g.res0Walk,g.mairEncodings,g.gptConfig,g.realmEL2⟩⟩

private theorem query_ready :
    ∀ t ∈ patterns, t.active query.word query.floor → Ready t.descriptor start := by
  intro t ht ha
  have hk := active_unique masks_separated ht row_mem ha row_active
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ready | exfalso; revert hk; decide +kernel

private noncomputable def dispatched : State :=
  {start with regs := Register.SEE.set 2148 start.regs}

private theorem to_finish :
    ∃ u : State, u.regs = dispatched.regs ∧ u.mem = start.mem ∧
      u.events = start.events ∧ ∀ (real : Type) [SailReal real] (pc : Int),
        (__DecodeA64 (real := real) pc query.word : SailM Unit) start =
          (finish fields 128).run u := by
  let a := BtiStep.bumpsState (lengthSites false dispatched.regs) dispatched
  let h := BtiStep.bumpsState (hostSites dispatched.regs) (bumpState 1710 a)
  let mid := BtiStep.bumpsState (el2Sites dispatched.regs) h
  have ar : a.regs = dispatched.regs := BtiStep.bumpsState_regs _ _
  have ma := Ld1bRegistry.bumps_mem (lengthSites false dispatched.regs) dispatched
  have mh := Ld1bRegistry.bumps_mem (hostSites dispatched.regs) (bumpState 1710 a)
  have mm := Ld1bRegistry.bumps_mem (el2Sites dispatched.regs) h
  refine ⟨mid,by simp only [mid,h,BtiStep.bumpsState_regs,bump_regs,ar],
    mm.1.trans (mh.1.trans ma.1),mm.2.trans (mh.2.trans ma.2),?_⟩
  intro real _ pc
  have r := ready
  change (__DecodeA64 (real := real) pc 0xe40fe000#32 : SailM Unit) start = _
  rw [← encoding,(binding fields).dispatch real pc start (decide_eq_true r.seeLt)]
  refine (decode_eq fields dispatched true ⟨r.el0,r.aarch64,r.noAArch32Above,r.aa64el0,
    r.securityEncoding,r.implementationParameters⟩ rfl).trans ?_
  exact gate_run_st dispatched fields checks

end IsaWitness.Chip.GB10.St1bRegistry.Negative
