module
public import IsaWitness.Std.Arch.Exception.Internal.EntryIesb
public import IsaWitness.Std.Model.Regime
import IsaWitness.Std.Arch.Exception.Internal.EntryHeadRuns
import IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
import IsaWitness.Std.Arch.Exception.Internal.EntryCatchRuns
import IsaWitness.Std.Arch.Exception.Internal.EntrySErrorRuns
import IsaWitness.Std.Arch.Exception.Internal.EntryVectorRuns
import IsaWitness.Std.Arch.Exception.Internal.EntrySyncRuns
public import IsaWitness.Std.Arch.Exception.Defs.EntryReportRuns
import IsaWitness.Std.Arch.Exception.Internal.EntryReadRuns
import IsaWitness.Std.Arch.Exception.Internal.EntrySveRuns
import IsaWitness.Std.Arch.Exception.Internal.EntryVectorOffsetFrame
import IsaWitness.Std.Arch.Exception.Internal.EntrySpsrFrame
import IsaWitness.Std.Arch.Exception.Defs.Trace
import IsaWitness.Std.Arch.Exception.Internal.EntryPostPstate
import IsaWitness.Std.Arch.Exception.Defs.RdFrames
import IsaWitness.Std.Arch.Exception.Internal.EntryReportEl1Frame
import IsaWitness.Std.Arch.Exception.Internal.EntryReportEl2Frame
import IsaWitness.Std.Arch.Exception.Internal.EntryReportEl3Frame
import IsaWitness.Std.Arch.Exception.Internal.EntrySaveFrame
import IsaWitness.Std.Arch.Exception.Internal.EntrySveFrame
import IsaWitness.Std.Kit.Tools.ReadCongr
import all IsaWitness.Std.Arch.Exception.Internal.EntryPostRuns
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesbSuffix
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.EntryLiveness` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.EntryLiveness`). -/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Exception.Iesb IsaWitness.Std.SimdAccess IsaWitness.Std.Mem IsaWitness.Std.Kit.StepRuntime
namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

/-- The implementation facts used by the AArch64 entry success proof. -/
def EntryLivenessConfig (r : Regs) : Prop :=
  featureAt r .FEAT_AA64EL0 = true ∧ featureAt r .FEAT_AA32EL0 = false ∧ noAArch32Above r ∧
    featureAt r .FEAT_SME = false ∧ featureAt r .FEAT_RME = false ∧ featureAt r .FEAT_PFAR = false ∧
    featureAt r .FEAT_BRBE = false ∧ featureAt r .FEAT_GCS = false ∧ ImplementationParametersWellFormed r

/-- The report-producing classes, IRQ, and FIQ handled by ordinary EL0 entry. -/
def EntryLivenessKind (kind : Exception) : Prop :=
  EntryReportKind kind ∨ kind = .Exception_IRQ ∨ kind = .Exception_FIQ

/-- The exception record facts established by the synchronous and interrupt producers. -/
def EntryLivenessRecord (r : Regs) (rec : ExceptionRecord) : Prop :=
  EntryLivenessKind rec.exceptype ∧
    (EntryReportReadsLength rec.exceptype → r.«__ThisInstrEnc» ≠ .__T16) ∧
    rec.pavalid = false

end IsaWitness.Std.Exception
