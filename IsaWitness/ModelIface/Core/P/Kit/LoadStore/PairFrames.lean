/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.UserView.ReadOk

@[expose] public noncomputable section

/-! The exception level survives a successful store: one success-projection frame on `Mem_set__2`,
the store every
`Mem_set` wrapper calls (`Mem_set`, `Mem_set__1`, `Mem_set__2`; the plain, paired and ordered
writes). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit

/-- The exception level, as a projection of the state. -/
def pstateEL (s : State) : BitVec 2 := s.regs.PSTATE.EL

theorem pstateEL_occ (site : Nat) :
    Kit.Core.SuccessFrame.Preserves pstateEL (PreSail.occLabel site : SailM ChoiceLabel) := by
  intro s a t h
  cases h
  rfl

-- Named memSet2_execLevel heartbeat exception (1M, one frame for all three Mem_set wrappers)
-- approved by boss-e4b5,
-- bus 20261204T200658.997743Z-3ab1; it replaces the 4M memSet_execLevel frame.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.LdstKit.pstateEL_occ" in
source_success_projection_frame memSet2_execLevel :
  (fun (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (ispair hi : Bool) (v : BitVec (size *
      8)) =>
    Mem_set__2 va size acc ispair hi v) using pstateEL

/-- A successful `Mem_set__2` (ordered paired store) keeps EL0. -/
theorem memSet2_ok_el0 (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (ispair hi : Bool)
    (v : BitVec (size * 8)) (s t : State) (done : Mem_set__2 va size acc ispair hi v s = .ok () t)
    (el0 : s.regs.PSTATE.EL = 0#2) : t.regs.PSTATE.EL = 0#2 :=
  (memSet2_execLevel va size acc ispair hi v s () t done).trans el0

/-- A successful `Mem_set__1` (paired store) keeps EL0. -/
theorem memSet1_ok_el0 (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (ispair : Bool)
    (v : BitVec (size * 8)) (s t : State) (done : Mem_set__1 va size acc ispair v s = .ok () t)
    (el0 : s.regs.PSTATE.EL = 0#2) : t.regs.PSTATE.EL = 0#2 :=
  memSet2_ok_el0 va size acc ispair false _ s t done el0

/-- A successful `Mem_set` (plain store) keeps EL0. -/
theorem memSet_ok_el0 (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (v : BitVec (size * 8))
    (s t : State) (done : Mem_set va size acc v s = .ok () t) (el0 : s.regs.PSTATE.EL = 0#2) :
    t.regs.PSTATE.EL = 0#2 :=
  memSet2_ok_el0 va size acc false false _ s t done el0


end IsaWitness.Std.LdstKit
