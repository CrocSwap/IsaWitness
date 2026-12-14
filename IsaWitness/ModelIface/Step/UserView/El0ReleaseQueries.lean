/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.ModelIface.Step.Fetch.Internal.CycleFetchScope
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryCatchRuns
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.CatchSplit
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Seg
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Catch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.CatchSplit
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Seg
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.RmwFrame
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.Security
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Core.Tools.NoUser.Defs
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Draws
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Det
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Draws
public import IsaWitness.ModelIface.Core.Tools.Quiet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Endian
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Props
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDesc
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MpamEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.AccDescEL0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MpamEL0
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.Arch.Interface.UserView
import IsaWitness.ModelIface.Step.Fetch.Internal.CycleFetchScope
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Exception IsaWitness.Std.SimdAccess IsaWitness.Std.Mem

namespace IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxRecDepth 14000

/-- The EL2&0 translation bank supplies stage-1 enablement for each access kind. -/
theorem s1Enabled_host {s : State} (kind : AccessType)
    (m : _get_SCTLR_EL2_Type_M (Register.SCTLR_EL2.get s.regs) = 1#1) :
    runVal (AArch64_S1Enabled .Regime_EL20 kind) s = some true := by
  change some (_get_SCTLR_EL2_Type_M (Register.SCTLR_EL2.get s.regs) == 1#1) = some true
  rw [m]
  rfl

theorem alignment_at_host {s t : State} (el : (Register.PSTATE.get s.regs).EL = EL0)
    (regime : TranslationRegime EL0 s = .ok .Regime_EL20 t)
    (ctrl : _get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get t.regs) = 0#1) :
    runVal (AlignmentEnforced ()) s = some false := by
  unfold AlignmentEnforced
  simp only [PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
    pure, EStateM.pure, el, regime, runVal]
  change some (_get_SCTLR_EL2_Type_A (Register.SCTLR_EL2.get t.regs) == 1#1) = some false
  rw [ctrl]
  rfl

/-- The model's PA-width query returns any supported value stored in its implementation slot. -/
theorem paMax_from_slot {s : State} (wf : PAMaxWellFormed s.regs) :
    runVal (AArch64_PAMax ()) s = some (Register.__supported_pa_size.get s.regs) := by
  change Register.__supported_pa_size.get s.regs ∈ ([32,36,40,42,44,48,52,56] : List Int) at wf
  have readWidth : __IMPDEF_integer "Maximum Physical Address Size" s =
      .ok (Register.__supported_pa_size.get s.regs) s := rfl
  unfold AArch64_PAMax
  simp only [runVal, bind, EStateM.bind, readWidth]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at wf
  rcases wf with h | h | h | h | h | h | h | h <;> rw [h] <;> rfl

private def debugReadFrame (s : State) := (s.regs, s.mem, s.tags, s.events)
source_success_projection_frame haltingAllowed_frame :
  (fun (_ : Unit) => HaltingAllowed ()) using debugReadFrame

/-- MDE, the halting-debug control and the current non-secure EL0 context discharge the
two debug queries used in a translation's InScope premise. -/
theorem el0_scope_debug {s : State} (u : Debug.UserCtx s) (off : Debug.Off s)
    (noRme : featureAt s.regs .FEAT_RME = false) (sec : security0 s.regs = .SS_NonSecure) :
    (∃ g, runVal (AArch64_GenerateDebugExceptions ()) s = some g ∧
        (g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)) ∧
      runVal (HaltOnBreakpointOrWatchpoint ()) s = some false := by
  obtain ⟨g, _, generated, _⟩ := generateNS s u.el0 u.noAArch32Above u.securityEncoding sec
  refine ⟨⟨g, by simp only [runVal, generated], .inr off.mdscr.2⟩, ?_⟩
  obtain ⟨b, t, allowed⟩ := haltingAllowed_ok s noRme u.noAArch32Above
    (fun h => absurd (u.el0.symm.trans h) (by decide))
  have frame := haltingAllowed_frame () s b t allowed
  have same : Drive.Same s t := ⟨congrArg Prod.fst frame, congrArg (·.2.1) frame,
    congrArg (·.2.2.1) frame, congrArg (·.2.2.2) frame⟩
  obtain ⟨w, answer, hde, _, _⟩ := off.noHalt.edscr
  obtain ⟨_, read, _⟩ := answer t same
  cases b <;> simp
      [HaltOnBreakpointOrWatchpoint, runVal, bind, EStateM.bind, allowed, read, hde, pure,
       EStateM.pure]

/-- The actual descriptor returned for the fetch contains all the plain access fields. -/
theorem el0_fetch_descriptor {s : State} (u : Debug.UserCtx s)
    (sec : security0 s.regs = .SS_NonSecure) :
    ∃ a, ifetchAcc s = some a ∧ a.el = EL0 ∧ a.ss = .SS_NonSecure ∧
      a.acctype = .AccessType_IFETCH ∧ accessOf a true = fetchAccess ∧
      a.transactional = false ∧ a.nonfault = false ∧ a.firstfault = false ∧
      a.ls64 = false ∧ a.tagaccess = false ∧ a.a32lsmd = false := by
  obtain ⟨a, actual, fields⟩ :=
    ifetchAcc_scoped u.el0 u.noAArch32Above u.aa64el0 u.aarch64 u.securityEncoding sec
  exact ⟨a, actual, fields.el, fields.ss, fields.kind, fields.access, fields.plain⟩

end IsaWitness.Std.UserView
end
