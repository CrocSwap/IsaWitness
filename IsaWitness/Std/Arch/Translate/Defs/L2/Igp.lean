module
public import IsaWitness.Std.Arch.Translate.Internal.IgpCongr
public import IsaWitness.Std.Arch.Translate.Internal.L4Stmt

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.L2.Igp` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.L2.Igp`). -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep

set_option Elab.async false

namespace IsaWitness.Std.Translate.IgpCongr

end IsaWitness.Std.Translate.IgpCongr

namespace IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.IgpCongr

/-- `s` after the `InGuardedPage` write of `g`. -/
def igp (g : Bool) (s : State) : State := { s with regs := Register.InGuardedPage.set g s.regs }

/-- `t` with the leaf `d`'s guarded-page bit written, for an instruction fetch; `t` for a data access. -/
def regsAt (acc : AccessDescriptor) (d : BitVec 64) (t : State) : State :=
  if (acc.acctype == AccessType.AccessType_IFETCH) = true then igp (d.getLsbD 50) t else t

end IsaWitness.Std.Translate.Proof
