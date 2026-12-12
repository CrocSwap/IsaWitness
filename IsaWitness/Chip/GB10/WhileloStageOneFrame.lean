/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.WhileloStageOneEffect
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Kit.AddSubImm.Core.Defs
import all IsaWitness.Std.Cycle.RegistryV2.Sve.Descriptors
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Chip
open IsaWitness.Std.Forms.Sve.Whilelo IsaWitness.Std.RegistryV2 IsaWitness.Std.RegistryV2.Sve
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 14000

/-- Both libc byte comparisons use X2 as their upper bound. The source is
XZR for P0 and X6 for P1. Only the active VL/8 predicate bits are specified. -/
public theorem gb10_whilelo_stage_one_frame {real : Type} [SailReal real]
    (w : BitVec 32) (rn : BitVec 5) (pd : BitVec 4)
    (site : (w = 0x25221fe0#32 ∧ rn = 31 ∧ pd = 0) ∨ (w = 0x25221cc1#32 ∧ rn = 6 ∧ pd = 1))
    (s : State) (ready : Ready whilelo s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) (z : State)
    (ran : (__DecodeExecute (real := real) .__A64 w : SailM Unit) s = .ok () z) :
    let i := destination ⟨0,2,1,rn,pd⟩
    let n := (SimdLength.lengthAt s.regs).toNat / 8
    let lhs := operand 64 rn s.regs
    let rhs := operand 64 2 s.regs
    let nz := flags (Sail.BitVec.castWidth (Ones (n := n))) (generate n 1 lhs rhs (0 : BitVec n)) 8
    z.regs.gpr = s.regs.gpr ∧ z.regs._Z = s.regs._Z ∧ z.mem = s.mem ∧ z.tags = s.tags ∧
    z.regs.PSTATE = (Forms.AddSubImm.setNZCV nz s.regs).PSTATE ∧
    (∃ value, z.regs._P = s.regs._P.set i value) ∧
    ∀ j : Nat, j < n → j < 256 → z.regs._P[i].getLsbD j = decide (lhs.toNat + j < rhs.toNat) := by
  have word : encode ⟨0,2,1,rn,pd⟩ = w := by
    rcases site with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide +kernel
  rw [← word] at ran
  obtain ⟨⟨value,regs⟩,mem,tags,bits⟩ :=
    gb10_whilelo_stage_one_effect rn 2 pd s ready phase latch matched z ran
  refine ⟨?_,?_,mem,tags,?_,⟨value,?_⟩,bits⟩ <;> rw [regs] <;> rfl

end IsaWitness.Chip.GB10
