/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.Ld1bRegistryGate
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Lookup
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Bundle
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Chip.GB10.CntbRegistryReady
import all IsaWitness.Chip.GB10.S3StoreOkSat
public import IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.ReadyBtiStep

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Forms.Sve IsaWitness.Std.Forms.Sve.St1bBr IsaWitness.Std.SimdLength
open IsaWitness.Std.SimdAccess IsaWitness.Std.SveAccess IsaWitness.Std.Regime
namespace IsaWitness.Chip.GB10.St1bBrUnallocated
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 380000

@[expose] public section

open IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Chip.GB10.CntbRegistry (start)

def fields : St1bBr.Fields := ⟨0,31,0,0,0⟩

theorem encoding : St1bBr.encode fields = 0xe41f4000#32 := by decide +kernel

def row : Pattern model := ⟨st1bBrKey,st1bBr⟩

theorem row_mem : row ∈ patterns := by simp [patterns,row]

theorem row_active : row.active 0xe41f4000#32 (-1) := ⟨of_decide_eq_true rfl,by
  change 0xe41f4000#32 &&& st1bBr.mask = st1bBr.value
  decide +kernel⟩

def query : Query := ⟨0xe41f4000#32,-1,row,row_mem,row_active⟩

theorem ready : Ready st1bBr start := by
  have h := (gb10_discharges_L1 (vheWitnessMatches (-1)) (vheWitnessMairReady (-1))).userReady
    .«CNTD_R_S__» rfl rfl (by decide) (by intro _ h; cases h)
  refine ⟨rfl,rfl,h.aa64el0,by decide +kernel,(by intro k hk; cases hk),
    h.noAArch32Above,?_,?_,?_⟩
  · have impl := h.implementationParameters
    unfold ImplementationParametersWellFormed at impl ⊢
    exact impl
  · unfold SecurityEncodingValid
    exact h.securityEncoding
  · obtain ⟨a,b,c,d,e,f,g⟩ := h.census
    exact ⟨a,b,c,d,e,f,⟨g.res0Walk,g.mairEncodings,g.gptConfig,g.realmEL2⟩⟩

theorem query_ready : ∀ t ∈ patterns, t.active query.word query.floor → Ready t.descriptor start := by
  intro t ht ha
  have hk := active_unique masks_separated ht row_mem ha row_active
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ready | exfalso; revert hk; decide +kernel

noncomputable def dispatched : State :=
  {start with regs := Register.SEE.set 2095 start.regs}

noncomputable def exitState : State :=
  BtiStep.bumpsState (lengthSites false dispatched.regs) dispatched

theorem exit_frame : exitState.regs = dispatched.regs ∧ exitState.mem = start.mem ∧
    exitState.events = start.events :=
  ⟨BtiStep.bumpsState_regs _ _,Ld1bRegistry.bumps_mem _ dispatched⟩

end
end IsaWitness.Chip.GB10.St1bBrUnallocated
