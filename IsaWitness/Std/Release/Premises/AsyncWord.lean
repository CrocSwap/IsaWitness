/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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

theorem WordPremises357S.of_local_change (w : WordPremises357S inv s c acc)
    (regs : t.regs = s.regs) (kept : WalkBytesKept s t s.regs._PC acc c)
    (code : CodeBytesKept s t c acc) {acc' : AccessDescriptor}
    (eq : accessOf acc' true = accessOf acc true) : WordPremises357S inv t c acc' := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, by rw [regs]; exact w.ls64Out, w.invCanon⟩, ?_⟩
  all_goals
    intro alt ha pa a g p ok
    rw [regs, eq, kept.walk] at ha
    rw [code.word ha ok]
  · exact w.witnessed alt ha pa a g p ok
  · exact w.classified alt ha pa a g p ok
  · exact w.noLdxpDefect alt ha pa a g p ok
  · exact w.noImpDefSys alt ha pa a g p ok
  · rw [regs]
    exact w.esbCfg alt ha pa a g p ok
  · exact w.word357 alt ha pa a g p ok

theorem L1CycleStartPremises357S.of_local_change (h : L1CycleStartPremises357S inv s c acc)
    (regs : t.regs = s.regs) (kept : WalkBytesKept s t s.regs._PC acc c)
    (code : CodeBytesKept s t c acc) (chip : ChipPremises t) (os : OsMaintainedPremises t) :
    ∃ a, accessOf a true = accessOf acc true ∧ L1CycleStartPremises357S inv t c a := by
  obtain ⟨a, eq, hRun⟩ := h.runState.of_local_change regs kept code
  exact ⟨a, eq, chip, os, h.word.of_local_change regs kept code eq, hRun⟩

end
end IsaWitness.Std.Release

