/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.CntbRegistryReady
public import IsaWitness.Std.Forms.Sve.Write.Frame
public import IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Patterns
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace IsaWitness.Chip.GB10.Ld1bBrSP
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
@[expose] public section

def fields : Forms.Sve.Ld1bBr.Fields := ⟨0,0,31,0⟩

/-- LD1B Z0.B, P0/Z, [SP, X0]. -/
theorem encoding : Forms.Sve.Ld1bBr.encode fields = 0xa40043e0#32 := by decide +kernel

def setup (mask : BitVec 16) (base : BitVec 64) (r : Regs) : Regs :=
  Forms.Sve.Write.updateP 0 (mask.zeroExtend 256) {r with gpr := r.gpr.set 0 base, SP_EL0 := 1}

noncomputable def start (mask : BitVec 16) (base : BitVec 64) : State :=
  {CntbRegistry.start with regs := SimdReg.updateZ 0 123 (setup mask base CntbRegistry.start.regs)}

def row : Pattern model := ⟨ld1bBrKey,ld1bBr⟩

theorem row_mem : row ∈ patterns := by simp [patterns,row]

theorem row_active : row.active 0xa40043e0#32 (-1) := ⟨of_decide_eq_true rfl,by
  change 0xa40043e0#32 &&& ld1bBr.mask = ld1bBr.value
  decide +kernel⟩

def query : Query := ⟨0xa40043e0#32,-1,row,row_mem,row_active⟩

theorem ready (mask : BitVec 16) (base : BitVec 64) : Ready ld1bBr (start mask base) := by
  have h := CntbRegistry.ready
  refine ⟨h.el0,h.aarch64,h.aa64el0,?_,(by intro k hk; cases hk),h.noAArch32Above,?_,?_,?_⟩
  · exact Int.lt_trans h.seeLt (by decide +kernel : cntb.seeIndex < ld1bBr.seeIndex)
  · have impl := h.implementationParameters
    unfold ImplementationParametersWellFormed at impl ⊢
    exact impl
  · unfold SecurityEncodingValid
    exact h.securityEncoding
  · obtain ⟨a,b,c,d,e,f,g⟩ := h.census
    exact ⟨a,b,c,d,e,f,⟨g.res0Walk,g.mairEncodings,g.gptConfig,g.realmEL2⟩⟩

theorem query_ready (mask : BitVec 16) (base : BitVec 64) :
    ∀ t ∈ patterns, t.active query.word query.floor → Ready t.descriptor (start mask base) := by
  intro t ht ha
  have hk := active_unique masks_separated ht row_mem ha row_active
  simp only [patterns,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ready mask base | exfalso; revert hk; decide +kernel

end
end IsaWitness.Chip.GB10.Ld1bBrSP
