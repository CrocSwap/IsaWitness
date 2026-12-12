/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbPilot
public import IsaWitness.Chip.GB10.S3StoreOkSat
public import IsaWitness.Std.Cycle.RegistryV2.Sve.RegisteredWord
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace IsaWitness.Chip.GB10.CntbRegistry
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
public section

/-- GB10 writable mapping with the pilot's EL2 and EL3 SVE enables. -/
noncomputable def start : State :=
  let base := IsaWitness.Chip.GB10.S3StoreOkSat.s1
  let r := Register.CPTR_EL3.set (_update_CPTR_EL3_Type_EZ (Register.CPTR_EL3.get base.regs) 1#1) base.regs
  {base with regs := Register.CPTR_EL2.set (_update_CPTR_EL2_Type_ZEN (Register.CPTR_EL2.get r) 3#2) r}

@[expose] def row : Pattern model := ⟨cntbKey,cntb⟩

theorem row_mem : row ∈ patterns := by simp [patterns,row]

theorem row_active : row.active 0x0420e3e0#32 (-1) := ⟨of_decide_eq_true rfl,by
  change 0x0420e3e0#32 &&& cntb.mask = cntb.value
  decide +kernel⟩

@[expose] def query : Query := ⟨0x0420e3e0#32,-1,row,row_mem,row_active⟩

theorem ready : Ready cntb start := by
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

end
end IsaWitness.Chip.GB10.CntbRegistry
