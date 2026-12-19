/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.SvcDecode

/-!
# EL0 boundary projections (D1040 Phase 0 [F], Lane L1 / M2)

Definitions only, no OS concepts. Matches v10 `IsaWitness.Std.Release.Boundary`.
-/

@[expose] public noncomputable section

namespace IsaWitness.Std.Release.Boundary
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- The local exclusive monitor flag (`__ExclusiveMonitorSet`). -/
def monitorArmed (s : State) : Bool := Register.__ExclusiveMonitorSet.get s.regs

/-- `ESR_ELx` at the exception-entry state `t`, for its non-EL0 level. -/
def entryEsr (t : State) : BitVec 64 :=
  if t.regs.PSTATE.EL = 1#2 then t.regs.bank_BitVec_64 .ESR_EL1
  else if t.regs.PSTATE.EL = 2#2 then t.regs.bank_BitVec_64 .ESR_EL2
  else t.regs.bank_BitVec_64 .ESR_EL3

/-- `FAR_ELx` at the exception-entry state `t`, for its non-EL0 level. -/
def entryFar (t : State) : BitVec 64 :=
  if t.regs.PSTATE.EL = 1#2 then t.regs.bank_BitVec_64 .FAR_EL1
  else if t.regs.PSTATE.EL = 2#2 then t.regs.bank_BitVec_64 .FAR_EL2
  else t.regs.bank_BitVec_64 .FAR_EL3

/-- The SVC word fetched by the cycle starting at `s`, if it fetched an A64 SVC. -/
def cycleSvcWord (s : State) : Option (BitVec 32) :=
  match Exception.SvcDecode.cycleA64Word s with
  | some w => if Exception.SvcDecode.IsSvcWord w then some w else none
  | none => none

/-- The entry receipt of a cycle from `s` that entered an exception at `t`. -/
def entryReceipt (s t : State) : BitVec 64 × BitVec 64 × Option (BitVec 32) :=
  (entryEsr t, entryFar t, cycleSvcWord s)

end IsaWitness.Std.Release.Boundary
