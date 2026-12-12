/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbRegistryReady
public import IsaWitness.Std.Forms.Sve.Dup.Fields
public import IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Forms.Sve.Dup.Fields
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace IsaWitness.Chip.GB10.DupRegistry
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
@[expose] public section

def fields : Forms.Sve.Dup.Fields := ⟨3,0,0⟩

/-- DUP Z0.D, X0. -/
theorem encoding : Forms.Sve.Dup.encode fields = 0x05e03800#32 := by decide +kernel

def input : BitVec 64 := 0x0123456789abcdef#64

noncomputable def start : State :=
  let r := CntbRegistry.start.regs
  {CntbRegistry.start with regs := SimdReg.updateZ 0 0 {r with gpr := r.gpr.set 0 input}}

def row : Pattern model := ⟨dupKey,dup⟩

theorem row_mem : row ∈ patterns := by simp [patterns,row]

theorem row_active : row.active 0x05e03800#32 (-1) := ⟨of_decide_eq_true rfl,by
  change 0x05e03800#32 &&& dup.mask = dup.value
  decide +kernel⟩

def query : Query := ⟨0x05e03800#32,-1,row,row_mem,row_active⟩

theorem ready : Ready dup start := by
  have h := CntbRegistry.ready
  refine ⟨h.el0,h.aarch64,h.aa64el0,?_,(by intro k hk; cases hk),h.noAArch32Above,?_,?_,?_⟩
  · exact Int.lt_trans h.seeLt (by decide +kernel : cntb.seeIndex < dup.seeIndex)
  · have impl := h.implementationParameters
    unfold ImplementationParametersWellFormed at impl ⊢
    exact impl
  · unfold SecurityEncodingValid
    exact h.securityEncoding
  · obtain ⟨a,b,c,d,e,f,g⟩ := h.census
    exact ⟨a,b,c,d,e,f,⟨g.res0Walk,g.mairEncodings,g.gptConfig,g.realmEL2⟩⟩

theorem query_ready :
    ∀ t ∈ patterns, t.active query.word query.floor → Ready t.descriptor start := by
  intro t ht ha
  have hk := active_unique masks_separated ht row_mem ha row_active
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ready | exfalso; revert hk; decide +kernel

end
end IsaWitness.Chip.GB10.DupRegistry
