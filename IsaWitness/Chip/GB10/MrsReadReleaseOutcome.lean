/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.MrsReadClassifierContext
public import IsaWitness.Chip.GB10.MrsKnownKeyOutcome
public import IsaWitness.Chip.GB10.MrsUndefinedOutcome
public import IsaWitness.Chip.GB10.MrsDefaultOutcome
public import IsaWitness.Chip.GB10.MrsReadReachedPhase
public import IsaWitness.Std.UserView.Decode.Forms.Internal.SystemReadNoSError
import all IsaWitness.Std.Forms.System.Registers

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.System
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- These selector families have decoder outcomes on the general matched GB10 EL0 state. -/
def MrsDirectSelector (x : Mrs.Fields) : Prop :=
  (∃ reg : UserSysReg, Mrs.selector x = reg.key) ∨
    Mrs.selector x ∈ MrsRead.undefinedKeys ∨ MrsOrdinaryDefault x

theorem gb10_mrs_direct_outcome {real : Type} [SailReal real] (x : Mrs.Fields) (s : State)
    (ready : UserReady Mrs.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) (direct : MrsDirectSelector x) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Mrs.encode x)) s := by
  rcases direct with ⟨reg, key⟩ | key | fallback
  · exact gb10_mrsKnownKey_selected x s reg key ready phase encoding matched
  · exact gb10_mrsUndefined_selected x s key ready phase encoding matched
  · exact gb10_mrsOrdinaryDefault_selected x s fallback ready phase encoding matched

/-- Only selectors outside the direct families use the measured VHE state and the EL0 classifier. -/
theorem gb10_mrs_release_of_classifier {real : Type} [SailReal real] (x : Mrs.Fields) (s : State)
    (ready : UserReady Mrs.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) (shape : ¬ MrsDirectSelector x → VheWitnessShape s)
    (classified : ¬ MrsDirectSelector x → ∀ u, SysEl0Ctx u.regs → El0UserOK (Mrs.execute x u)) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Mrs.encode x)) s := by
  by_cases direct : MrsDirectSelector x
  · exact gb10_mrs_direct_outcome x s ready phase encoding matched direct
  · exact gb10_mrs_selected_of_el0UserOK x s ready phase encoding (shape direct) (classified direct)

/-- Every MRS selector has a checked outcome. The already measured VHE state is
needed only where the direct EL0 outcome lemmas do not apply. -/
theorem gb10_mrs_release_outcome {real : Type} [SailReal real] (x : Mrs.Fields) (s : State)
    (ready : UserReady Mrs.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) (shape : ¬ MrsDirectSelector x → VheWitnessShape s) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Mrs.encode x)) s := by
  by_cases direct : MrsDirectSelector x
  · exact gb10_mrs_direct_outcome x s ready phase encoding matched direct
  · exact gb10_mrs_selected_of_avoidsSError x s ready phase encoding (shape direct)
      (sysRegRead_noSError _ _ _ _ _ _ _)

end IsaWitness.Chip.GB10
end
