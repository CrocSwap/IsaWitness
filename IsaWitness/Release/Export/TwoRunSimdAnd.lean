/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.And
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedAlu
import IsaWitness.ModelIface.Core.Export.RealCarrier

public section
namespace IsaWitness.Release.Export.TwoRunSimd
open Sail ArmFull IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.Release.TwoRun.Simd
open IsaWitness.Forms.Impl.Forms.VectorLogical.And
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
open IsaWitness.Release.Export.InstructionFacts.TwoRun (mappedAlu)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

export _root_.IsaWitness.Release.TwoRun.Simd (and_step)

theorem mapped_enabled (i : Int) : Enabled i start := by
  have hb : start.regs.PSTATE.BTYPE = 0#2 := mappedAlu.1.2.2.1
  constructor
  · intro _
    have hb' : (seen i start).regs.PSTATE.BTYPE = 0#2 := hb
    simp [btiFault, hb']
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · have hh : hostAt start.regs = true := by decide +kernel
      intro h
      exact absurd hh (Bool.eq_false_iff.mp (show hostAt start.regs = false from h))
    · intro _ _
      exact (by decide +kernel : el2TrapFpenDisabled start.regs = false)
    · intro _ _
      exact (by decide +kernel : el2TrapTfp start.regs = false)
    · exact (by decide +kernel : (hasEL3 start.regs && el3TrapEnabled start.regs) = false)
    · intro h
      exact absurd (show streaming start.regs = true from h) (by decide +kernel)

theorem and_ready : UserReady form start :=
  (IsaWitness.Release.TwoRun.AluWord.aluBase_stepInv 0).ready (by decide) rfl
    mappedAlu.1 mappedAlu.2

theorem w_and_step :
    ∃ (real : Type) (_ : SailReal real) (_ : Fields) (_ : Int) (s : State),
      UserReady form s ∧ Enabled form.seeIndex s := by
  obtain ⟨R, ⟨inst⟩⟩ := IsaWitness.ModelIface.Core.Export.realCarrier
  exact ⟨R, inst, ⟨0, 2, 1, 1⟩, 4096, start, and_ready, mapped_enabled _⟩

end IsaWitness.Release.Export.TwoRunSimd
