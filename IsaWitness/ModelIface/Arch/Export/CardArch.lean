/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.ModelIface.Arch.Translate.PropsDefs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.ArchFactsProof.Witness
import IsaWitness.ModelIface.Arch.Translate.Internal.Wf
import IsaWitness.ModelIface.Arch.Translate.Internal.PropsAddr
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCatchRuns
import IsaWitness.ModelIface.Arch.Exception.Internal.Run
import IsaWitness.ModelIface.Arch.Debug.Internal.Config
import IsaWitness.ModelIface.Arch.Debug.Internal.HaltingFrame

/-!
# `ModelIface.Arch.Export.CardArch`: translation and debug facts the cards cite

Re-exports translation and debug facts with explicit public statements, plus
`haltingAllowed_regs` and `haltOff`.
-/

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Regime IsaWitness.Std.Exception

namespace IsaWitness.ModelIface.Arch.Export.CardArch
set_option autoImplicit false
set_option maxRecDepth 40000

/-! ## Re-statements -/

theorem cfgAt_wf [IsaWitness.ModelIface.ModelFacts.ForArch]
    {s : State} {va : BitVec 64} {c : Cfg} (h : cfgAt s va = some c) : c.WF :=
  @IsaWitness.Std.Translate.Proof.cfgAt_wf _ s va c h

theorem tagInsensitive' [IsaWitness.ModelIface.ModelFacts.ForArch] (c : Cfg) (m : PhysMem) (acc : Access) (va va' : BitVec 64)
    (hia : c.iaBits ≤ 56) (htbi : c.tbi = true) (hf : !(acc.fetch && c.tbid) = true)
    (hv : va.setWidth 56 = va'.setWidth 56) :
    translate c m acc va' = translate c m acc va :=
  @IsaWitness.Std.Translate.tagInsensitive' _ c m acc va va' hia htbi hf hv

theorem edscr_read_run [IsaWitness.ModelIface.ModelFacts.ForArch] (s : State) :
    EDSCR_read () s = .ok (edscrB s.regs) s :=
  @IsaWitness.Std.Exception.edscr_read_run _ s

theorem edscrHaltFields [IsaWitness.ModelIface.ModelFacts.ForArch] (raw : BitVec 32) (channel : BitVec 2) :
    let view := Sail.BitVec.updateSubrange raw 30 29 channel
    _get_EDSCR_Type_HDE view = _get_EDSCR_Type_HDE raw ∧
    _get_EDSCR_Type_TDA view = _get_EDSCR_Type_TDA raw ∧
    _get_EDSCR_Type_STATUS view = _get_EDSCR_Type_STATUS raw :=
  @IsaWitness.Std.Debug.edscrHaltFields _ raw channel

theorem haltingAllowed_ok [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    (s : State) (noRme : featureAt s.regs .FEAT_RME = false)
    (no32 : noAArch32Above s.regs) (enabled : s.regs.PSTATE.EL = EL2 → (el2Enabled s).1 = true) :
    ∃ b t, HaltingAllowed () s = .ok b t :=
  @IsaWitness.Std.Exception.haltingAllowed_ok _ _ s noRme no32 enabled

/-! ## The halting query at EL0 -/

/-- A successful halting query leaves the registers unchanged. -/
theorem haltingAllowed_regs [IsaWitness.ModelIface.ModelFacts.ForArch]
    {u t : State} {c : Bool} (run : HaltingAllowed () u = .ok c t) : t.regs = u.regs :=
  IsaWitness.Std.Debug.haltingAllowed_regs run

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
