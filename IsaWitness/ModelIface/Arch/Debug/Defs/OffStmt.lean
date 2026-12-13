module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Arch.Exception.Defs.Drive

/-! Definitions of `IsaWitness.Std.Arch.Debug.Internal.OffStmt` (charter H6: definition-only module;
  the proofs stay in `IsaWitness.Std.Arch.Debug.Internal.OffStmt`). -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive (Keeps Same)
open ArmFull.Register (SPESampleInFlight PMCR_EL0 MDCR_EL2 PMUEventAccumulator __last_branch_valid
    EDECR MDSCR_EL1)

namespace IsaWitness.Std.Debug
set_option autoImplicit false



/-- O1 (per-form liftability): with the units off, in a user-level AArch64 context, a profiling call
of the step
schema is quiet. -/
@[expose] def ProfileOffStmt : Prop :=
  ∀ (s : State) (op : ProfOp), Off s → UserCtx s → Quiet op.run s ()


/-- O3: with the units off, in a user-level AArch64 context, the exception catch check is quiet. -/
@[expose] def CatchOffStmt : Prop :=
  ∀ s : State, Off s → UserCtx s → Quiet (CheckExceptionCatch true) s ()

end IsaWitness.Std.Debug
