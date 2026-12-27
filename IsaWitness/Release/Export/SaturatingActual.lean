/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SaturatingExit
public import IsaWitness.Release.Export.GuardActual
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.S3Undef

public noncomputable section
open IsaWitness.Release.Export.Access (AccessExit)
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
open IsaWitness.Forms.Impl.Forms.VectorArithmetic

namespace IsaWitness.Release.Export.Access.AccessExit
set_option autoImplicit false
local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

variable {W : Footprint} {x : State}

theorem satGuarded_actual {F : Type} {G : F → Type} {n : F → Nat}
    (geometry : (a : F) → Option (G a)) (dst : F → Fin 32)
    (sites : (a : F) → G a → List Nat)
    (value : (a : F) → G a → Regs → BitVec (n a) × Bool)
    (h : ∀ a g, Impl.SimdAccess.ReadsRegs Impl.VectorResult.reads (value a g)) (a : F) :
    AccessExit W x ((SaturatingResult.guardedExec geometry dst sites value h).prog a) :=
  satGuarded trapProjection geometry dst sites value h a

end IsaWitness.Release.Export.Access.AccessExit
