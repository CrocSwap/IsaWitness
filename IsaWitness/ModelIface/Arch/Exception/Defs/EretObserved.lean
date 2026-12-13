module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EretBranchReceipt
public import IsaWitness.ModelIface.Arch.Exception.Internal.EretPstateReceipt
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryRestore
public import IsaWitness.ModelIface.Arch.Exception.Internal.EretPstateReceipt
public import IsaWitness.ModelIface.Arch.Exception.Internal.EretBranchReceipt
public import IsaWitness.ModelIface.Arch.Exception.Internal.EretAfterPstate
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.EretObserved` (charter H6:
  definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.EretObserved`).
  -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg IsaWitness.Std.Regime

namespace IsaWitness.Std.Exception.Iesb

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000

omit hMF in
/-- The receipt of a successful ordinary AArch64 exception return, including when IESB is enabled.
The two query states are the actual source cuts after synchronization and clearing the instruction
step. -/
public def EretReceipt (spsr : BitVec 64) (s t : State) : Prop :=
    ∃ (illegal : Bool) (ss : BitVec 1) (target : BitVec 64) (d : EretDraws) (beforeIllegal beforeSs
        : State),
      beforeIllegal.regs = (eretClearInstructionStep s).regs ∧
      beforeIllegal.mem = s.mem ∧ beforeIllegal.tags = s.tags ∧ beforeIllegal.events = s.events ∧
      QueryD (IllegalExceptionReturn spsr) beforeIllegal illegal ∧
      IllegalExceptionReturn spsr beforeIllegal = .ok illegal beforeSs ∧
      QueryD (DebugExceptionReturnSS spsr) beforeSs ss ∧
      t.regs.PSTATE = eretPState (eretQueries s.regs illegal ss target) d spsr s.regs.PSTATE ∧
      t.regs._PC = target ∧ t.regs.Branchtypetaken = .BranchType_ERET ∧
      eretObservedFootprint.restore s.regs t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags

omit hMF in
public def ExceptionReturnObserved : Prop :=
  ∀ (pc spsr : BitVec 64) (s t : State), EretCtx spsr s → CatchQuiet s →
    AArch64_ExceptionReturn pc spsr s = .ok () t → EretReceipt spsr s t

end IsaWitness.Std.Exception.Iesb
