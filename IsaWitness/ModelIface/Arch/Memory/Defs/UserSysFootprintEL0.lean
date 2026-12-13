module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.SysTableCatalog
public import IsaWitness.ModelIface.Arch.Memory.Defs.CallFootprints
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg

/-! Definitions of `IsaWitness.Std.Arch.Memory.Internal.UserSysFootprintEL0` (charter H6:
  definition-only module; the proofs stay in
  `IsaWitness.Std.Arch.Memory.Internal.UserSysFootprintEL0`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SysTable IsaWitness.Std.Mem.CallFootprintCore
    IsaWitness.Std.Mem.CallFootprintFrames
set_option autoImplicit false

namespace IsaWitness.Std.Mem.UserSysFootprintEL0

def el0Writes : List Loc := memCallWrites ++ [.nzcv, .bBitVec_64 .TPIDR_EL0]

/-- The results an EL0 row access can have. -/
inductive Outcome (row : SysRow) (t : BitVec 5) (s : State) :
    EStateM.Result (Sail.Error ArmFull.exception) State Unit → Prop
  | read : Outcome row t s (.ok () (readEffect row t s))
  | write : Outcome row t s (.ok () (writeEffect row t s))
  | trap (sites : List Nat) (el : BitVec 2) (ec : Int) : Outcome row t s ((trapProg sites el ec).run
      s)
  | undef (sites : List Nat) :
      Outcome row t s ((Prog.skip (fun _ => sites) (.raise (fun _ => .Error_Undefined ()))).run s)

/-- The row of a (register, direction) access. -/
def rowOf : UserSysReg → Bool → Option SysRow
  | .tpidr_el0, true => some tpidrReadRow | .tpidr_el0, false => some tpidrWriteRow
  | .tpidrro_el0, true => some tpidrroReadRow | .dczid_el0, true => some dczidReadRow
  | .nzcv, true => some nzcvRead | .nzcv, false => some nzcvWrite
  | .fpcr, true => some fpcrReadRow | .fpcr, false => some fpcrWriteRow
  | .fpsr, true => some fpsrReadRow | .fpsr, false => some fpsrWriteRow
  | _, _ => none

end IsaWitness.Std.Mem.UserSysFootprintEL0
