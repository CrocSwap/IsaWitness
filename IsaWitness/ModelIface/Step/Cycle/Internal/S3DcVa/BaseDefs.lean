/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.S3DcVa

@[expose] public noncomputable section
open Sail
open ArmFull
open ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.ModelIface.Step.S3DcVa
set_option autoImplicit false

/-- From `Pre`, every result of `m` satisfies `StepOK Is Iw E`. -/
def G (Pre Is Iw E : State → Prop) {α : Type} (m : SailM α) : Prop :=
  ∀ s, Pre s → StepOK Is Iw E (m s)

/-- `StepOK` for an early-return (`SailME`) block. -/
def StepOKE {ε α : Type} (Is Iw E : State → Prop) :
    EStateM.Result (Sail.Error exception) State (Except (Sail.Error exception ⊕ ε) α) → Prop
  | .ok (.error (.inl (.User e))) t =>
      (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true ∧
      (if IsExceptionTaken e then E t else Iw t)
  | .ok (.error (.inl _)) _ => False
  | .ok (.error (.inr _)) t => Is t
  | .ok (.ok _) t => Is t
  | .error (.User e) t =>
      (IsSEE e || IsUNDEFINED e || IsUNPREDICTABLE e || IsExceptionTaken e) = true ∧
      (if IsExceptionTaken e then E t else Iw t)
  | .error _ _ => False

/-- `G` for an early-return (`SailME`) block. -/
def GE (Pre Is Iw E : State → Prop) {ε α : Type} (m : SailME ε α) : Prop :=
  ∀ s, Pre s → StepOKE Is Iw E (ExceptT.run m s)

/-- Pure-read (or cache-op event-appending) preservation of `ExecInvW W sX`. -/
def Ps (W : Footprint) (sX : State) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → ∃ v t, m s = .ok v t ∧
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags

end IsaWitness.ModelIface.Step.S3DcVa
