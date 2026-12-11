/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.UserView.Defs
public import IsaWitness.Std.Arch.Exception.Defs.SvcDecode

/-!
# The EL0 boundary projections (L1-API request, l6-2 draft for the arch-exception / userview owners)

Definitions only, no OS concepts. Layers above L1 (the contract interface, the IM, the L6 statement) read these
instead of unfolding model registers:
* `monitorArmed`: the local exclusive monitor as the model keeps it. NOTE: the model records only a flag
  (`__ExclusiveMonitorSet`), not an address or size, and an exclusive store's pass is a nondeterministic draw
  (`ExclusiveMonitor.passAt`). The user-visible monitor is therefore a `Bool`.
* `entryEsr` / `entryFar`: the syndrome and fault address at an exception-entry state, read at the entry's level
  (the same banking convention as `UserView.elrAt`).
* `cycleSvcWord`: the A64 word the cycle starting at `s` fetched, if it is an SVC (`SvcDecode.cycleA64Word` from the
  cycle-start state; `__TopLevel` begins with the same draw).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std

namespace IsaWitness.Std.Release.Boundary
set_option autoImplicit false

@[expose] public section

/-- The local exclusive monitor flag (set by a load-exclusive, `ExclusiveMonitor.setMonitor`). -/
def monitorArmed (s : State) : Bool := Register.__ExclusiveMonitorSet.get s.regs

/-- `ESR_ELx` at the exception-entry state `t`, for its (non-EL0) level. -/
def entryEsr (t : State) : BitVec 64 :=
  if t.regs.PSTATE.EL = 1#2 then t.regs.bank_BitVec_64 .ESR_EL1
  else if t.regs.PSTATE.EL = 2#2 then t.regs.bank_BitVec_64 .ESR_EL2
  else t.regs.bank_BitVec_64 .ESR_EL3

/-- `FAR_ELx` at the exception-entry state `t`, for its (non-EL0) level. -/
def entryFar (t : State) : BitVec 64 :=
  if t.regs.PSTATE.EL = 1#2 then t.regs.bank_BitVec_64 .FAR_EL1
  else if t.regs.PSTATE.EL = 2#2 then t.regs.bank_BitVec_64 .FAR_EL2
  else t.regs.bank_BitVec_64 .FAR_EL3

/-- The SVC word fetched by the cycle starting at `s`, if that cycle fetched an A64 SVC. -/
noncomputable def cycleSvcWord (s : State) : Option (BitVec 32) :=
  match Exception.SvcDecode.cycleA64Word s with
  | some w => if Exception.SvcDecode.IsSvcWord w then some w else none
  | none => none

/-- The entry receipt of a cycle from `s` that entered an exception at `t`: (ESR, FAR, SVC word). The contract
interface's `EntryInfo` is built from exactly these three. -/
noncomputable def entryReceipt (s t : State) : BitVec 64 × BitVec 64 × Option (BitVec 32) :=
  (entryEsr t, entryFar t, cycleSvcWord s)

end

end IsaWitness.Std.Release.Boundary
