module
public import IsaWitness.Std.Arch.Exception.Defs.RepSplit
public import IsaWitness.Std.Model.Regime
import IsaWitness.Std.Arch.Exception.Internal.Irq
import IsaWitness.Std.Arch.Exception.Defs.Svc
import IsaWitness.Std.Model.EndOfDecode
import IsaWitness.Std.Arch.Exception.Internal.EntryCatchRuns
import IsaWitness.Std.Arch.Exception.Internal.EntrySecurityState

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.EntryReportRuns` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.EntryReportRuns`). -/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime
open IsaWitness.Std.Exception.Drive (Keeps)

namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

/-- Exception classes covered by the ordinary EL0 reporting proof. -/
def EntryReportKind (kind : Exception) : Prop :=
  kind = .Exception_SupervisorCall ∨ kind = .Exception_Uncategorized ∨
  kind = .Exception_InstructionAbort ∨ kind = .Exception_SError ∨
  kind = .Exception_BranchTarget ∨ kind = .Exception_DataAbort ∨ kind = .Exception_SPAlignment ∨
        kind = .Exception_AdvSIMDFPAccessTrap ∨ kind = .Exception_FPTrappedException ∨
        kind = .Exception_SoftwareBreakpoint ∨ kind = .Exception_PACFail ∨
      kind = .Exception_PACTrap ∨ kind = .Exception_SystemRegisterTrap ∨ kind = .Exception_WFxTrap

/-- The covered classes for which the frozen AArch64 report reads the instruction length. -/
def EntryReportReadsLength (kind : Exception) : Prop :=
  kind = .Exception_SupervisorCall ∨ kind = .Exception_BranchTarget ∨ kind = .Exception_DataAbort ∨
      kind = .Exception_AdvSIMDFPAccessTrap ∨ kind = .Exception_FPTrappedException ∨
      kind = .Exception_SoftwareBreakpoint ∨ kind = .Exception_PACFail ∨
      kind = .Exception_PACTrap ∨ kind = .Exception_SystemRegisterTrap ∨ kind = .Exception_WFxTrap

end IsaWitness.Std.Exception
end
