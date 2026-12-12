/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.AsyncWord
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Arch.Exception.Internal.Entry
public import IsaWitness.Std.Release.Premises.AsyncCode
public import IsaWitness.Std.Release.Premises.DefsV2357S
import all IsaWitness.Std.Release.Premises.DefsV2357S
public import IsaWitness.Std.Release.Premises.FetchAccRegs
import IsaWitness.Std.Arch.Memory.Internal.StoreLocal
public import IsaWitness.Std.Release.Premises.AsyncRun
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchScope
public import IsaWitness.Std.Release.Premises.ResetRun
public import IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import all IsaWitness.Std.Release.Premises.Defs
import all IsaWitness.Std.Cycle.Defs.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem IsaWitness.Std.Regime
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Release
set_option autoImplicit false
public section

variable {s t : State} {acc : AccessDescriptor} {c : Cfg} {inv : InventoryWitnesses}

theorem ChipPremises.of_regs_eq (chip : ChipPremises s) (regs : t.regs = s.regs) :
    ChipPremises t := by
  cases chip
  constructor <;> rw [regs] <;> assumption

theorem OsMaintainedPremises.of_regs_eq (os : OsMaintainedPremises s)
    (regs : t.regs = s.regs) (el : s.regs.PSTATE.EL = 0#2)
    (dbg : Debug.Off t) (ram : DataMemoryBacked t) : OsMaintainedPremises t := by
  refine ⟨?_, dbg, ?_, ?_, ?_, Store.memPremises_regs os.memCfg el regs, ?_, ?_, ram⟩
  · rw [regs]; exact os.software
  · unfold Exception.CatchQuiet; rw [regs]; exact os.catchQuiet
  · rw [regs]; exact os.cycleReady
  · rw [regs]; exact os.syncCfg
  · unfold PerfUserAccessOff; rw [regs]; exact os.pmuUserOff
  · rw [regs]; exact os.noStep

theorem L1CycleStartPremises357S.of_local_memory (h : L1CycleStartPremises357S inv s c acc)
    (regs : t.regs = s.regs) (kept : WalkBytesKept s t s.regs._PC acc c)
    (code : CodeBytesKept s t c acc) (dbg : Debug.Off t) (ram : DataMemoryBacked t) :
    ∃ a, accessOf a true = accessOf acc true ∧ L1CycleStartPremises357S inv t c a :=
  h.of_local_change regs kept code (h.chip.of_regs_eq regs)
    (h.osMaintained.of_regs_eq regs h.runState.el0 dbg ram)

end
end IsaWitness.Std.Release

