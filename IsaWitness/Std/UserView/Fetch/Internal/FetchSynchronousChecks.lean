/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Exception.Internal.EntryInterruptLevel
public import IsaWitness.Std.UserView.DecodeEL0.CacheWalkDebugQuery
public import IsaWitness.Std.UserView.Entry.Internal.SynchronousEntry
import all IsaWitness.Std.Arch.Exception.Internal.EntryInterruptLevel
import all IsaWitness.Std.UserView.DecodeEL0.CacheWalkQueries
import all IsaWitness.Std.UserView.DecodeEL0.CacheWalkDebugQuery
import all IsaWitness.Std.Arch.Translate.Internal.Run

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Kit.Tools.NoUser
open IsaWitness.Std.UserView.Decode.CacheQuery IsaWitness.Std.Translate.Proof
namespace IsaWitness.Std.Exception

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 3400000

private theorem elevated_noUser (action : SailM Unit) (noUser : NoUser action) : ElevatedUser action := by
  intro s err t _ actual
  exact (noUser s err t actual).elim

private theorem prefix_quiet {α : Type} {action : SailM α} (quiet : Quiet action) : GoodPrefix action :=
  prefix_ok _ (fun s => by
    obtain ⟨v, ran⟩ := quiet s
    exact ⟨v, s, ran, rfl⟩)

local macro "fetch_entry_step" : tactic => `(tactic| first
  | with_reducible exact elevated_terminal _ _ _ _
  | with_reducible refine elevated_bind ?_ (fun _ => ?_)
  | with_reducible refine elevated_ite _ _ _ ?_ ?_
  | with_reducible exact elevated_noUser _ (nu_pure _)
  | with_reducible refine prefix_bind ?_ (fun _ => ?_)
  | with_reducible refine prefix_ite _ _ _ ?_ ?_
  | with_reducible exact prefix_read _
  | with_reducible exact prefix_pure _
  | with_reducible exact pollRoute_el2Enabled
  | with_reducible exact pollRoute_addr
  | with_reducible exact pollRoute_syndrome _
  | with_reducible exact prefix_quiet (Quiet.boolAt _)
  | with_reducible exact prefix_quiet (Quiet.intAt _)
  | with_reducible exact pollRoute_occ _
  | with_reducible exact pollRoute_undefBool _
  | exact prefix_quiet (by unfold undefined_ExceptionRecord; quiet_tac))

private theorem pcAlignmentFault_elevated : ElevatedUser (AArch64_PCAlignmentFault ()) := by
  unfold AArch64_PCAlignmentFault
  repeat fetch_entry_step

private theorem checkPCAlignment_elevated : ElevatedUser (AArch64_CheckPCAlignment ()) := by
  unfold AArch64_CheckPCAlignment
  refine elevated_bind pollRoute_addr fun _ => ?_
  refine elevated_ite _ _ _ pcAlignmentFault_elevated (elevated_noUser _ (nu_pure ()))

private theorem checkIllegalState_elevated : ElevatedUser (AArch64_CheckIllegalState ()) := by
  unfold AArch64_CheckIllegalState
  repeat fetch_entry_step

source_no_user debugTarget_noUser_for_step : DebugTarget ()

private theorem prefixDebugTarget : GoodPrefix (DebugTarget ()) :=
  ⟨debugTarget_noUser_for_step, fun s =>
    congrArg (fun r => entryLevelControls {s with regs := r}) (IsaWitness.Std.UserView.debugTarget_regs s)⟩

private theorem prefixDebugExceptions : GoodPrefix (AArch64_GenerateDebugExceptions ()) :=
  ⟨debugNoUser, fun s =>
    congrArg (fun r => entryLevelControls {s with regs := r}) (debugRegs s)⟩

private theorem prefixSetInstructionStep (value : Bool) :
    GoodPrefix (writeReg Register.__InstructionStep value : SailM Unit) :=
  prefix_ok _ (fun _ => ⟨_, _, rfl, rfl⟩)

private theorem prefixDidNotStep : GoodPrefix (SoftwareStep_DidNotStep ()) := by
  unfold SoftwareStep_DidNotStep __UNKNOWN_boolean
  repeat fetch_entry_step

private theorem prefixSteppedEX : GoodPrefix (SoftwareStep_SteppedEX ()) := by
  unfold SoftwareStep_SteppedEX __UNKNOWN_boolean
  repeat fetch_entry_step

private theorem softwareStepException_elevated : ElevatedUser (AArch64_SoftwareStepException ()) := by
  unfold AArch64_SoftwareStepException
  repeat (first
    | fetch_entry_step
    | exact pollRoute_assert _ _
    | exact prefixDidNotStep
    | exact prefixSteppedEX)

private theorem checkSoftwareStep_elevated : ElevatedUser (CheckSoftwareStep ()) := by
  unfold CheckSoftwareStep
  repeat (first
    | fetch_entry_step
    | exact prefixDebugTarget
    | exact pollRoute_aarch32 _
    | exact prefixDebugExceptions
    | exact prefixSetInstructionStep _
    | exact softwareStepException_elevated)

end IsaWitness.Std.Exception
end
