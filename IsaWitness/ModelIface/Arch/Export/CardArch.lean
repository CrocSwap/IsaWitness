/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Translate.Internal.Wf
public import IsaWitness.ModelIface.Arch.Translate.Internal.PropsAddr
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCatchRuns
public import IsaWitness.ModelIface.Arch.Exception.Internal.Run
public import IsaWitness.ModelIface.Arch.Debug.Internal.Config
public import IsaWitness.ModelIface.Arch.Debug.Internal.HaltingFrame

/-!
# `ModelIface.Arch.Export.CardArch`: translation and debug facts the cards cite

The re-statements have the statement of the named internal theorem
(`type_of%`) and are proved by it. Two statements are new:
`haltingAllowed_regs` (a successful halting query leaves the registers
unchanged) and `haltOff` (at EL0 with halting debug disabled, no instruction
halts on a breakpoint or watchpoint).
-/

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Regime IsaWitness.Std.Exception

namespace IsaWitness.ModelIface.Arch.Export.CardArch
set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## Re-statements -/

theorem cfgAt_wf :
    type_of% @IsaWitness.Std.Translate.Proof.cfgAt_wf :=
  @IsaWitness.Std.Translate.Proof.cfgAt_wf

theorem tagInsensitive' :
    type_of% @IsaWitness.Std.Translate.tagInsensitive' :=
  @IsaWitness.Std.Translate.tagInsensitive'

theorem edscr_read_run :
    type_of% @IsaWitness.Std.Exception.edscr_read_run :=
  @IsaWitness.Std.Exception.edscr_read_run

theorem edscrHaltFields :
    type_of% @IsaWitness.Std.Debug.edscrHaltFields :=
  @IsaWitness.Std.Debug.edscrHaltFields

theorem haltingAllowed_ok :
    type_of% @IsaWitness.Std.Exception.haltingAllowed_ok :=
  @IsaWitness.Std.Exception.haltingAllowed_ok

/-! ## The halting query at EL0 -/

/-- A successful halting query leaves the registers unchanged. -/
theorem haltingAllowed_regs : type_of% @IsaWitness.Std.Debug.haltingAllowed_regs :=
  @IsaWitness.Std.Debug.haltingAllowed_regs

/-- At EL0 without RME and without AArch32 above, with halting debug disabled
in the external debug status view, no instruction halts on a breakpoint or
watchpoint. -/
theorem haltOff [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] (u : State)
    (rme : featureAt u.regs .FEAT_RME = false)
    (no32 : noAArch32Above u.regs) (el : u.regs.PSTATE.EL = 0#2)
    (hde : _get_EDSCR_Type_HDE (edscrB u.regs) = 0#1) :
    runVal (HaltOnBreakpointOrWatchpoint ()) u = some false := by
  obtain ⟨c,t,allowed⟩ := IsaWitness.Std.Exception.haltingAllowed_ok u rme no32
    (fun e => absurd (el.symm.trans e) (by decide))
  have regs : t.regs = u.regs := haltingAllowed_regs allowed
  have read := IsaWitness.Std.Exception.edscr_read_run t
  have hde' : _get_EDSCR_Type_HDE (edscrB t.regs) = 0#1 := by rw [regs]; exact hde
  cases c <;> simp
    [HaltOnBreakpointOrWatchpoint, runVal, bind, EStateM.bind, allowed, read, hde', pure,
      EStateM.pure]

end IsaWitness.ModelIface.Arch.Export.CardArch
end
