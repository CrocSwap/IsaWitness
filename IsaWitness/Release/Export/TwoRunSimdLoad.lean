/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.Simd.Load
public import IsaWitness.Release.Export.TwoRunSimdAnd
import IsaWitness.ModelIface.Core.Export.RealCarrier

public section
namespace IsaWitness.Release.Export.TwoRunSimd
open Sail ArmFull IsaWitness.Std IsaWitness.Std.SimdAccess
open IsaWitness.Release.TwoRun.Simd
open IsaWitness.Forms.Impl.Forms.SimdFpImmediate.Ldur
open IsaWitness.Forms.Impl.Forms.SimdFpUnsigned (transferSize)
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
open IsaWitness.Release.Export.InstructionFacts.TwoRun (mappedAlu)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

export _root_.IsaWitness.Release.TwoRun.Simd (ldur_step ldur_reserved)

theorem ldur_ready : UserReady form start :=
  (IsaWitness.Release.TwoRun.AluWord.aluBase_stepInv 0).ready (by decide) rfl
    mappedAlu.1 mappedAlu.2

theorem ldur_enabled : LoadEnabled form.seeIndex 0 start :=
  ⟨(mapped_enabled _).1, (mapped_enabled _).2.toFPAccess, by intro he; exact absurd he (by decide)⟩

theorem w_ldur_step :
    ∃ (real : Type) (_ : SailReal real) (x : Fields) (_ : Int)
      (w : IsaWitness.Forms.Impl.LdstKit.VectorTransferSize) (s : State),
      transferSize x.high x.size = some w ∧ UserReady form s ∧
      LoadEnabled form.seeIndex x.rn s := by
  obtain ⟨R, ⟨inst⟩⟩ := IsaWitness.ModelIface.Core.Export.realCarrier
  exact ⟨R, inst, ⟨3, 0, 0, 0, 3⟩, 4096, .double, start, rfl, ldur_ready, ldur_enabled⟩

theorem w_ldur_reserved :
    ∃ (real : Type) (_ : SailReal real) (x : Fields) (_ : Int) (s : State),
      transferSize x.high x.size = none ∧ UserReady form s ∧
      (featureAt s.regs .FEAT_BTI = true → btiFault (seen form.seeIndex s) = false) := by
  obtain ⟨R, ⟨inst⟩⟩ := IsaWitness.ModelIface.Core.Export.realCarrier
  exact ⟨R, inst, ⟨1, 1, 0, 31, 7⟩, 4096, start, rfl, ldur_ready, (mapped_enabled _).1⟩

end IsaWitness.Release.Export.TwoRunSimd
