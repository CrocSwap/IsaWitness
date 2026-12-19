/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs

@[expose] public noncomputable section
open Sail
open Sail.ConcurrencyInterfaceV1
open ArmFull
open ArmFull.Functions
open IsaWitness.Std
open IsaWitness.Std.Forms.AddSubShift
namespace IsaWitness.Std.Leak
set_option autoImplicit false

/-- A read-only run at `s`: every normal end preserves `regs`, `mem`, `events`, `tags`. -/
def ZROVAt {α : Type} (s : State) (m : SailM α) : Prop :=
  ∀ u a t, u.regs = s.regs → u.mem = s.mem → u.events = s.events → u.tags = s.tags →
    m u = .ok a t →
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.events = s.events ∧ t.tags = s.tags

/-- Every normal end of `m` reaches `AArch64_MemZero (rd64 x s.regs) .CacheType_Data`
after a read-only prefix preserving `regs, mem, events, tags`. -/
def ToZeroVAt (x : BitVec 5) (s : State) (m : SailM Unit) : Prop :=
  ∀ u t, u.regs = s.regs → u.mem = s.mem → u.events = s.events → u.tags = s.tags →
    m u = .ok () t →
      ∃ u1, u1.regs = s.regs ∧ u1.mem = s.mem ∧ u1.events = s.events ∧ u1.tags = s.tags ∧
        AArch64_MemZero (rd64 x s.regs) .CacheType_Data u1 = .ok () t

end IsaWitness.Std.Leak
