/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.LogicalLanes
public import IsaWitness.Release.Export.TwoRunSimdAnd
import IsaWitness.ModelIface.Core.Export.RealCarrier

public section
namespace IsaWitness.Release.Export.TwoRunSimd
open Sail ArmFull IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.Release.TwoRun.Simd
open IsaWitness.Forms.Impl.Forms.VectorLogical.OrrReg
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
open IsaWitness.Release.Export.InstructionFacts.TwoRun (mappedAlu)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

export _root_.IsaWitness.Release.TwoRun.Simd (and_lanes orr_lanes orr_step)

theorem orr_ready : UserReady form start :=
  (IsaWitness.Release.TwoRun.AluWord.aluBase_stepInv 0).ready (by decide) rfl
    mappedAlu.1 mappedAlu.2

theorem w_orr_step :
    ∃ (real : Type) (_ : SailReal real) (_ : Fields) (_ : Int) (s : State),
      UserReady form s ∧ Enabled form.seeIndex s := by
  obtain ⟨R, ⟨inst⟩⟩ := IsaWitness.ModelIface.Core.Export.realCarrier
  exact ⟨R, inst, ⟨1, 2, 1, 2⟩, 4096, start, orr_ready, mapped_enabled _⟩

end IsaWitness.Release.Export.TwoRunSimd
