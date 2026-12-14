/- BttPreserved B1: the cycle pieces do not change Branchtypetaken (whole-run frames, ok and error).
    -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleStmt
public import IsaWitness.ModelIface.Step.Cycle.Defs.CycleBtt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePost
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Off.SpePre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.OffStmt
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Tools.FootprintFrame
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CS
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Closure.CSKeep
public import IsaWitness.ModelIface.Core.Interface.S1
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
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
public import IsaWitness.ModelIface.Core.Tools.NoReturn
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrameLeaves
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
open IsaWitness.Std
set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

def bttP (s : State) := s.regs.Branchtypetaken

/- userPrefix and userEnd are not unconditional frames: their debug-catch
    (EDESR != 0 -> Halt -> FailTransaction
TMFAIL), SSAdvance and SPEPostExecution paths reach BranchTo (TMFAIL / EXCEPTION, never
    RESET). They are handled
under StepReady (EdesrZero; Debug.Off MDSCR.SS = 0; speHooks_off) in a separate lemma. -/

source_projection_frame userFetchAddr_btt : (userFetchAddr : SailM (BitVec 64)) using bttP
source_projection_frame cycleDraws_btt : (cycleDraws : SailM InterruptReq) using bttP
source_projection_frame userMid_btt : fun (e : __InstrEnc) (w : BitVec 32) =>
    (userMid e w : SailM Unit)
    using bttP


/-! B1, remaining pieces: userPrefix and userEnd with the three premise-gated calls cut out. -/

source_projection_frame userPrefixCore_btt : (userPrefixCore : SailM (__InstrEnc × BitVec 32))
    using bttP
source_projection_frame pmuEvent_btt : fun (e : BitVec 16) => PMUEvent e using bttP
source_projection_frame ssAdvance_btt : fun (u : Unit) => SSAdvance u using bttP
source_projection_frame userEndCore_btt : (userEndCore : SailM Unit) using bttP

/-- A branch hint with a non-RESET type leaves Branchtypetaken non-RESET (the value lemma for
    BranchTo). -/
theorem hint_branch_ne (b : BranchType) (hb : b ≠ BranchType.BranchType_RESET) (s t : State)
    (h : Hint_Branch b s = .ok () t) : BttNotReset t.regs := by
  simp only [Hint_Branch, writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet] at h
  injection h with _ h
  subst h
  exact hb


/-- A Quiet run keeps Branchtypetaken (it is outside CycleAmbient). -/
theorem quiet_btt {α : Type} {x : SailM α} {s : State} {v : α} (h : Debug.Quiet x s v) :
    ∃ t, x s = .ok v t ∧ t.regs.Branchtypetaken = s.regs.Branchtypetaken := by
  obtain ⟨t, hrun, -, -, -, -, hr⟩ := h
  refine ⟨t, hrun, ?_⟩
  have := congrArg Regs.Branchtypetaken hr
  simpa [Footprint.restore, CycleAmbient, Loc.copy] using this

/-- SPEPostExecution keeps Branchtypetaken under Debug.Off (burn-5 speHooks_off). -/
theorem spePost_btt (s : State) (hoff : Debug.Off s) :
    ∃ t, SPEPostExecution () s = .ok () t ∧ t.regs.Branchtypetaken = s.regs.Branchtypetaken :=
  quiet_btt ((Debug.Off.speHooks_off s hoff).2)


open IsaWitness.Std.Kit.Core.ObservationFrame
def edesrP (s : State) := s.regs.bank_BitVec_32 Bank_BitVec_32.EDESR
source_projection_frame userPrefixA_btt : (userPrefixA : SailM (__InstrEnc × BitVec 32)) using bttP
source_projection_frame userPrefixA_edesr : (userPrefixA : SailM (__InstrEnc × BitVec 32))
    using edesrP
source_projection_frame userEndTail_btt : (userEndTail : SailM Unit) using bttP

theorem userEnd_split : (userEnd : SailM Unit) = (do SPEPostExecution (); userEndTail) := by
  simp only [userEnd, userEndTail]

/-- B1: userEnd keeps Branchtypetaken under Debug.Off (any result). -/
theorem userEnd_btt (s : State) (hoff : Debug.Off s) : bttP (stateOf (userEnd s)) = bttP s := by
  obtain ⟨t, ht, hb⟩ := spePost_btt s hoff
  rw [userEnd_split]
  show bttP (stateOf (EStateM.bind (SPEPostExecution ()) (fun _ => userEndTail) s)) = bttP s
  simp only [EStateM.bind, ht]
  rw [userEndTail_btt t]
  exact hb

theorem userPrefix_split : (userPrefix : SailM (__InstrEnc × BitVec 32)) = (do
    let r ← userPrefixA
    let w ← readReg Register.EDESR
    if ((! (IsZero w)) : Bool) then (do
      CheckPendingOSUnlockCatch ()
      CheckPendingResetCatch ()
      CheckPendingExceptionCatch true)
    else pure ()
    pure r) := by
  simp only [userPrefix, userPrefixA, bind_assoc, pure_bind]

/-- B1: userPrefix keeps Branchtypetaken when EDESR = 0 (CycleReady.edesrZero): the debug catch is
    skipped. -/
theorem userPrefix_btt (s : State) (hz : EdesrZero s.regs) : bttP (stateOf (userPrefix s)) = bttP s
    :=
  by
  rw [userPrefix_split]
  show bttP (stateOf (EStateM.bind userPrefixA _ s)) = bttP s
  have he := userPrefixA_edesr s
  have hb := userPrefixA_btt s
  unfold EStateM.bind
  rcases h : userPrefixA s with ⟨r, t⟩ | ⟨e, t⟩
  · rw [h] at he hb
    simp only [stateOf] at he hb
    have hzt : t.regs.bank_BitVec_32 Bank_BitVec_32.EDESR = 0#32 := by
      simp only [edesrP] at he; rw [he]; exact hz
    simp [bind, EStateM.bind, PreSail.readReg_apply, readReg, hzt, IsZero, pure, EStateM.pure,
          stateOf]
    exact hb
  · rw [h] at hb; exact hb

